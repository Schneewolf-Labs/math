import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c0M : Machine 4 := unpackMachine4 69315257
noncomputable def c0tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc00739e88d5c000d53007c00039e855f0000e7a2f570000180000000006014c400001803d5c0000600f57000354c
noncomputable def c0tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39cf5840038073d6172ae01cf58407a8003d390000000c806ae5000060d7298000f88557a8003d39
noncomputable def c0tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970316720616) c0tll c0tlr
noncomputable def c0trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ae5007cbb2000039eb078f574e7a8aa8d5d39ea2a957a800070e00000190e080004e7a38201ea0001c380038003a92
noncomputable def c0trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7298000100eae88e73aea72ae000ebcaae50e7ac5e746a01cdd38003807ac5672ae01eb1580038e73aea
noncomputable def c0tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816270) c0trl c0trr
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2947704896865) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 11 3 5 0xe55d57aba3501eb57463571eae729957280038000), c0t⟩
theorem c0tll_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tll.values = true := by
  decide +kernel
theorem c0tlr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tlr.values = true := by
  decide +kernel
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970316720616) c0tll c0tlr (by decide +kernel) c0tll_closed c0tlr_closed
theorem c0trl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0trl.values = true := by
  decide +kernel
theorem c0trr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0trr.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816270) c0trl c0trr (by decide +kernel) c0trl_closed c0trr_closed
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2947704896865) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 133315257
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b519b9400018340798003b39000038c6d4400a00718d853100000804f37000354400000000600f37000018001e8000e3600000003201
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6769ca60000403729800132880798071746000e01da9394cc8000992000e000e648000463638266660000e08000006438201e60001c380000e36a1e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xa66599980f33cdce5326e5666799ce739c0038000), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 197315257
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5000060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da7298000100c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e620e0000e094c4000038200000190e080038003992
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1130515923842) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e729937294c4310741ce739c0038000), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1130515923842) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 261315257
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5000060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7298000100d08400004036210000100d4c4000040301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5326e52988621084200038000), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 453315257
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe738000382e9ce0000e080038073d61ab940022cc407a8003d39000039cf58400c00739e80000000c804f57000354c00000000600f57000018001f0000e7a2ae5000060d
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e73aea7298000100c003807ac563d5c045a2a807a807374eaba20022b680038003a92000039eb0780004e7a3828d7a0000e08000006438201ea0001c39d1a8000ea2
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3011711599490) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e600200018000), (unpackWindows 11 3 5 0x11af5d1a80f5aba27abaae557a7e9ce739c0038000), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3011711599490) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 517315257
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0b673800038201e6000f0e40038071c59000038c716400b00718e00000000c804f37000354400000000600f37000018001ec000e3826e5000060d
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6789ca600004039b940022ac80798071746000e01e2d380038003992000038e2c78000463838255760000e08000006438201e60001c39caa8000da2
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3003121664898) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x155db95501e679ba6e55767d9ce739c0038000), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3003121664898) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 773315257
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc00739e88d5c000d53007c00039e855f0000e7a14ce000099000000000600f570000180bd5c0000600f57000354c
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ae50e73d61000e01cf585cab8073d61000039cf58407a8003d39531200008040000003201ab94000183557a8003d39
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970316720616) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ae5027abb272980013898f574e7a8aa8d5d39ea2a80038003a9200000190e080004e7a38201ea0001c380000e7ac1e
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ca6000048372ae004eba80038e73aeaaba239ceba9cab807ac5601ea01cdd39d1a807374e000e01eb15aae50e7ac5e
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1475992356686) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1968705715569) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 11 3 5 0xe55d57aba3501eb57463571eae729957280038000), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970316720616) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1475992356686) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1968705715569) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 837315257
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5000060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da7298000120c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e624e0000e094c4800038200000190e080038003992
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267954877314) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e729937294c4b12749ce739c0038000), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267954877314) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 901315257
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5000060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7298000120d29480004836252000120d4c4800048301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5326e52989625294a40038000), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1029315257
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc40100768000355c0001a003555705ce8000001005738a000259300000000000c0075ce000003007d7380000809075ce0000ca54
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4d71c00001c0871c7000007025c71c00001c08000700355c691d738025940a5f5ce009650290075c000370e400000d555c69
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408511519394829) c9tll c9tlr
noncomputable def c9trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5df5c96507ce800000d571a1e0075c96507ce97393000017120000000c41c080000555707020075c0000383800070000d712
noncomputable def c9trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x38a300000240c75ce000113827d73800044e0977d700024e667d77c02595d0801d700354e560001c00dc697800070d555772
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 129600648009538) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251612069103362) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x96435550035400090000c0000), (unpackWindows 14 3 6 0x7d77c75df5df5ce4d70075d73937d73875ce5ce2935c75c71c71c70001c0000), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408511519394829) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trl.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trr.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 129600648009538) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251612069103362) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1093315257
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc805d1c00039e8003001ce7a2aec00739e83d5c000d533b57000354c00000000600f5700001808d7c000060007c00039e8
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x643823d5c39cf587b570e73d61746a000f5e6ae88073d61ab940026cc407a8003d39000e01cf5840000e73d61
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2947689743885) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf570e7ac46ed5c04da2a807ace7aebaaf6b39ebae9d1a8000f2601ea0001c380038003a92000039eb078f5701368aa
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ca60000483000e39ceba8f5e8e73aeaed7a39cebaaae8807ac5601ea01cdd3abda807374e000e01eb15aae88009ada
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4077818195014) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82289538) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e600240018000), (unpackWindows 11 3 5 0x1daf4f5ed7b5746a03d6ae8f6ae3d5d57280038000), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2947689743885) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4077818195014) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82289538) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1157315257
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ae5000020101f0000e7a1cac00039e8003001ce7a2357000050c00000000600f57000018055f80000600f57000354c
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2353800038272ae000f5c4e738000382a9ce0000e0aae50073d61ab94000183407a8003d39000e01cf5840000e73d61
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x235700048aa000039eb079cab8000e263d5c00122aaae88000a9200000190e080004e7a38201ea0001c380038003a92
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ca60000483ab9401eb17aae88073aea000e39ceba807a807374e8d5c39ea2aaae50009bb2746a000dd38003807ac56
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054161217706) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999978365826) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 12 3 5 0x72aee8d407ad5d18d5c7abaae546a7a9ce739c0038000), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054161217706) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999978365826) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 261355257
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e080004e7a38201ea000f4e40038073d61000039cf58400c00739e80000000c804f57000354c00000000600f57000018001f0000e7a2ae5000060d
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf57000c82baba00002ccec8400004038590000100dd0b0000403000e01eb1580038e73aea000e000ea480000e7ac1e01ea01cdd390840000403
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883345166) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 9 3 5 0x3a1601eb5740f5742c8b21084200038000), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883345166) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 453355257
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc000730ccfc300cc3300f0c3c033000c3030ccc03f0
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd0c34fc10f073c1ff070c133043013007c010307cc1
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf23ccbf32f3cbc320ccb0320f3403230cb332
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303cc0c003f33bfcec00f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 901355257
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e080004e7a38201ea000f4e40038073d61000039cf58400c00739e80000000c804f57000354c00000000600f57000018001f0000e7a2ae5000060d
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf57000c8ababa20002ecee9480004838dd2000120dd1b8000483000e01eb1580038e73aea000e000ea480000e7ac1e01ea01cdd392948000483
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883345166) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 9 3 5 0x3a3701eb5744f5746e9ba5294a40038000), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883345166) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1093355257
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30001c03330cc3330f00fc333000c303003c33f0
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d0334fc1ff0400df3043c103070c133073c1
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fc8f32fcc8cf2f0c833200cb03230cb332
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cccffce00cf0333c3bf0ef03830ecc3bcce
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 69395257
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ae5000020101f0000e7a000c00739e872ac000e7c2357000050c000000006014d400001803d5c0000600f57000354c
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa9ce0000e080000e73d6139ce0000e0aae50073d59ab940001a35ca68003e2101ea000f4e40038073d61
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x235700048aa000e000ea480000e7ac1e3d5c00122a807a800070e746a0000e080000064382000139e8e0aae88000a92
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x729a000100eae88073aea000e39ceba807a807374e8d5c39ea2aaae5007cb36746a000dd38003807ac56
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054161217706) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2427596047234) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 12 3 5 0x746a03d6ae8c6ae3d5ce536ae546a7a9ce739c0038000), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054161217706) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2427596047234) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 133395257
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b519b940001a340798003b39000038c6d4400a00718d853500000804f37000354400000000600f37000018001e8000e3600000003201
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6769ca68000403729a00132880798071746000e01da9394dc8000992000e000e64800046363826e660000e08000006438201e60001c380000e36a1e
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xa6e5b9980f33cdce5366e5666799ce739c0038000), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 197395257
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5000068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da729a000100c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e6a0e0000e094d4000038200000190e080038003992
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1130515923842) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e729b37294d4350741ce739c0038000), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1130515923842) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 261395257
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5000068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x729a000100d08400004036a10000100d4d4000040301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5366e529a86a1084200038000), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 389395257
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73d6139ce0000e0807a8003d39ab940001a35cab0000e21000e01cf58407c00039e8003001ce7a2ae50008b3400000000600f5700001803d5c000d5300000003201
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ca88000af2729a000100eae5001c8da01ea01cdd38003807ac56000e39ceba807a800070e000e000ea4800000643828d4e0000e0951a8000382000139e8e080000e7ac1e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2917222318978) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x151a80f572a27abaae546a7a9ce739c0038000), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2917222318978) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 453395257
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26e5001aad5000e01c71666e5000068d9b940022ad40798003c3901ec000e38000b00718e000000000600f3700001803cdc000d5100000003201
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1caa8000d2372aa00035ac0038078b4e000e38c6789ca68000403000e000e6480000e38b1e00000190e08000463838201e60001c380798071746
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 5 3 5 0xf33cdd37280038000), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 517395257
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabb001ce7a007c00039e87470000e7a000c00739e872ac0003e80f57000354c00000000600f5700001808d5c0000603b57000354c
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e080000e73d613d5c39cf587b570e73d61ab94007f5640038073d61ab940001a3407a8003d39746a000f4e6ae88073d61
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed5c39eb11807ace7aebaaf6b39ebae8f570e7ac463d5c0fea2abb5703fa8aa01ea0001c380038003a92000039eb07aae50008b36
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ca68000403ed7a39cebaaae8801faea746a0001df80038e73aeaaf6a01cdd38003807ac56aba201eb158f5e8e73aea
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816270) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82289538) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1f1ce601cc0018000), (unpackWindows 11 3 5 0x1daf4f5ed7b5746a03d6ae8f6ae3d5d57280038000), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816270) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82289538) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 773395257
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc00739e853520000806357000354c01f0000e7a1cab00139e83d5c0001532357000054c00000000600f57000018053780002640f57000354c
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d4e0000e09ca68013d7139ce0000e0aa738000382ab9409cf5640038073d610000000c806ae5000068d01ea000f4e40000e73d61
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2947689742849) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf574e7a8aa8d5d39ea2a9ca68004e263d5c00122aa35700048aaaba20002a480038003a9200000190e080004e7a38201ea0001c380000e7ac1e
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x729a000120eae88273aea000e39cebaaae88e73aea746a01cdd38003807ac5601ea004dd39d1a801374e01ea01cdd380038273aea
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2947692342070) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999978365826) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 12 3 5 0x746a03d6ae8c6ae3d5ce536ae546a7a9ce739c0038000), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2947689742849) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2947692342070) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999978365826) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 837395257
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5000068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da729a000120c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e6a4e0000e094d4800038200000190e080038003992
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267954877314) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e729b37294d4b52749ce739c0038000), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267954877314) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 901395257
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5000068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x729a000120d29480004836a52000120d4d4800048301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5366e529a96a5294a40038000), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1029395257
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5528000369694a0000da59b940001a3694a0009a6c0000000c805caa0000da572a800269b007b00038e0002c01c63826e50009a3400000000600f3700001803cdc000d51154a0009a6c
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x154d8000483a536000120c0038e319e201e601c5d180038078b4e729a000120c079800070e000e000e6480000064382000e01c71640000e31c59000118e0e080000e38b1e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614923321) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 8 3 5 0xa528aa51caa00f33cdd37280038000), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614923321) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 1157395257
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x39ce0000e0aa738000382000e01cf586ae5000068d01ea000f4e40000e73d6155b8000080407c00039e8003001ce7a1cab0000e2400000000600f5700001803d5c000d5300000003201
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cab00048f2729a000120c003807ac56ab940026cd807a807374e000e39ceba95688000a92000e000ea480004e7a382b46a0000e08000006438201ea0001c380000e7ac1e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2427596047234) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 11 3 5 0xe55ad1a80f555a27abaae546a7a9ce739c0038000), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2427596047234) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 453435257
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc000730ccfc300cc3300f0c3c033000c3030ccc03f0
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d0cf4fc10f073c1ff070c13307f01cc04f010307cc1
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf23ccbf32f3cbc320ccb0320ff403230cb332
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3f33bfcec30f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1093435257
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1030700cc3333ccc3c03f000c303003c33f0
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d03f43fdcf04fc13307cc10f07fc1
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff2ccc8f3230cbc320ccbf32
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc3bcce0c3b30e3c3bfce
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 1285283297
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa801c636007a00038d853e8000e36000a00718d852180000600f35000344400000000600f3500001807cd400006033350003444
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64382000038c6d44f350e31b51ccd438c6d440038071b5101e6000eca54f98003b299a90000f4c66a78071b51
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf350e36a3eccd401e9e88079c636caa9e6718db2a80000e36a1e01e600014394f9800050e000e000e648f35007a7a2
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4000060f3cf238c676b33c8e319da9a9e000e7aa6a78076a4e01e601c551a7998071546000e01da9380038e319da
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518935296574) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x199e4f3ccf3353e603ce6a7e66a3cd535200038000), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518935296574) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 2565283297
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0a273800038201e2000e8a4003806fa49000037be924009006f7d052180000804f15000343c00000000600f15000018001e4000df400000003201
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe37be34a2a4000060f8a900012ec8078806f53e000e01d251948b8000892000e000e2480003df438245e20000e08000006438201e200014380000df491e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235049898882) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 10 3 5 0x148ba2f101e278aa2a45e2789ce739c0038000), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235049898882) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 3845283297
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038261ce0000e080788003a29000e01be9240000defa4901e4000df40009006f7d000000000600f1500001803c54000d0f00000003201
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a90000183c078806f53e000e01d25180038def8d201e20001438003800389252180000e0800000643820000f7d0e080000df491e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1151990760322) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 9 3 5 0xf1521878aa2a4218761ce739c0038000), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1151990760322) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 5253283297
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x700cc3333ccc3c03f000c303003c33f0
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323f07fc100c83c1c304cc1f3073c1
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bcf23fcbff23ccbf32f0c8332ccc8cf2
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fccecc38f0efc3bfce
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 5509283297
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccfc300cc3330f000c303003c03f0
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8fc1ff043c1c304cc1f3073c1
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3bff2f03bcf23ccbf3233c8ff2
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ffce3c3bf0ef338003
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 5893283297
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccfc300cc3330f000c303003c03f0
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf04fc1ff07cc103070c133043c1
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0effc800ec03bcf23ccbf3233c8ff2
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033fccecc38f0efc3bfce
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 6149283297
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccfc300cc3330f000c303003c03f0
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8fc1ff043c1c304cc1f3073c1
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3bff2f03bcf23ccbf3233c8ff2
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ffce3c3bf0ef338033
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 7685283297
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a00038d83cd4000d110f35018f4443cd4c63d110f35018c7a000000000600f3500001803cd40031e80f35318c7a0
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01c6d44079818fb2901e6c63eca4000000320101e8c63e36000a00718d80028c7c63600798003b29
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32750762200) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x798071546000e000e6480000e36a1e0000f8da8780004636382000038c6d440003e31b5100000190e08079800050e
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a90c6318fe6a4000c63f9a9006318fc003be319da000e01da938003b1f6a4e000e38c676a6a4000060f
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32667276614) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 991894353) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8c4718b1f100e2c63c0c7b18c031800300018000), (unpackWindows 4 3 5 0x1e679a80038000), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32750762200) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32667276614) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 991894353) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 8965283297
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x367380003829ece0000e080000e31b5101e6000eca40038071b5139ce0000e0800a00718d80000000c804f35000344400000000600f35000018001e8000e360f35000c721
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6a4000060f3cf200326e80798071546000e01da9380000e36a1e01e6063b2a8079800050e00000190e080004636382000e000e64a7998000db2
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3521202094978) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e200300018000), (unpackWindows 10 3 5 0x333d9e799e6603ccf354f67d9ce739c0038000), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3521202094978) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 10245283297
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc9ce0000e09f938000382000e01c6d440000e31b5139ce0000e0800a00718d80000000c804f35000344400000000600f35000018001e8000e3600798003b29
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da9a90000183e6a78000cb201e601c55180038076a4e000e000e6480000e36a1e00000190e08000463638201e60001438f35000c7a2
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1442169488258) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0x29f901e7353cf353f27c9ce739c0038000), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1442169488258) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 11653283297
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1030700cc3333ccc3c03f000c303003c33f0
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8032c0c8c32cf04fc13307cc10f07fc1
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bff2f03830e33cbcf2ccc8f32fcc8ff2
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f303003c0cf000f003fc3bcceff38303
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 11973283297
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x7001c33300ccc333cc0fc00f0c3c033000c3030ccc33f0
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32ff073c13f04032f3070c13307301f00430103043c1
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3b30e303800ec03bc0e3fc8cf2f3c8f320ccb332fccbff2
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c00f030c3c30c3f0030c0ffcefc3bcce000f303
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 12293283297
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300700cc3333ccc3c03f000c303003c33f0
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbfc10ccb3320f073c1c304cc1f304fc1
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30effc800e33cbcf23fcb00e
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcccc00f033f033f33bfce00cc333
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 12613283297
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cccf333f0c03330c03c30f000c3030ccc03f0
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbfc10ccb3320f073c1c304cc1f304fc1
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33b30e3c3bf0effcbc0e33cbcf23fc830e
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cfcccc0f300cf0330ccc3f3
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 14085299297
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38c7164e7380003829b10000f4f588d000050d01e6000f0c40038071c594694000080407b00038e0002c01c6381887800018000000000600f3600001803cd8000d1100000003201
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e319e29b100001e3c0798071646000038e2c7988d0004aaa000e01e2d38079800060e46aa00026480000064382acce0000e0b5598000382000118e0e080038003992
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xc4691aaeab301e679b26c4566799ce739c0038000), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c45M : Machine 4 := unpackMachine4 14085307297
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115b00038e03cd4000d111f35000344401ec000e3811a5000018000000000600f350000180acd400006014868000180
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe31c599a90000f4d40038071c59522a01c71651598003c29522c01c6380000000320101e6000f0a548d0003c29
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953255136) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f3546387a2000e000e6480000e38b1e3cd518e1e89159800050e00000190e08000463838201e6000143948d000050e
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4000068f000e38c678a6a78e319e29a9001e2baa6a40e38b5653e601c55180038078b4e522a01e2d3948a80039e2
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655378414681) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xa46948aa2b353e603ce6a7be6a3cd535200038000), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953255136) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655378414681) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 14085315297
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45ac000ecd6d6b0003b358a90000ecd4000000320101e2000e8a548b0003b3501e4000df42d6680001803c54000d0f1486800018000000000600f150000180459a0000600009006f7d0
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x116b000068fb5ac0001a3e2a4000068f000e01d25180038def8d2522c0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xb5ac8b5948b00f13c5515200038000), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14085331297
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b00038e001ec3d3e380f3500034443cd43d3d110f35574f4443cd401e9e80f350eba7a000000000600f350000180521a0000600f3556ba7a0
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79d74fc299a90000f4d4000000320101e6000f0a40798f4fc29521a01d6ba14868eb5ae8002c01c638000b69f18e0521a000eba1486d6b5ae8
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33109113056) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003992000038e2c780000064382000118e0e08079800050e000fa7c71640000e31c599a903ad74d66a456b5d35000e01c71640003e31c59
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a915ae9afe6a4000068f9a9001e9afe6a40eba6bf000fa7e2d380038e319e201e601c5518079e9f1546000e01e2d38003be319e2
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65243934) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655364013365) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5d0eba00f55ad475a80757c6238c74f88071ae9e3d3c0018000), (unpackWindows 5 3 5 0xf33cd535200038000), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33109113056) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65243934) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655364013365) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14085347297
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aac01c638007b00038e053ec000e38000b00718e0521a0000600f35000344400000000600f3500001807d5400006037350003444
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64382000038c7164f350e31c59dcd438c71640038071c5901e6000f0a54fa8003c299a90000f8d66a78071c59
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf350e38b3edcd401f1e88079c638daa9ee718e36a80000e38b1e01e600014394fa800050e000e000e648f35007c7a2
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4000068f3cf638c678b73d8e319e29a9e000ebca6a78078b5601e601c551a7b98071546000e01e2d380038e319e2
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3793813211966) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73630594) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1b9ecf3da9f59ee603ce6a7ee6a3cd535200038000), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3793813211966) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73630594) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 14085395297
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45ee000eed6f7b8003bb58a90000eed4000000320101e2000e8a548b8003bb501e4000df42f7680001803c54000d0f1486800018000000000600f15000018045da0000600009006f7d0
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x117b800068fbdee0001a3e2a4000068f000e01d25180038def8d2522e0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xbdee8bdd48b80f13c5515200038000), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14085411297
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7b0f6f8e06d1bb7edf4007b00038e06d1a01edf40f353f6f444521a01edf41486edfb7d03cd4000d110f35007b7a03cd5b7ede81486800018000000000600f3500001806d1a0000600f350f6f444
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28da0003db59a90000f6d50da0003db501e63dbf0a4000000320101e6000f0a4079bf6fc29521afdbe9b14868f6fa6c6d1a3dbe9b14868003a6c002c01c638000b6df18e06d1a000e9b1b46bf6fa6c
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33084078304) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e38b1e000e000e6480000e38b1e000118e0e080003e31c5900000190e08079800050e000fb7c71668da3f6fdb5000e01c71666a43f6fdb543683dbf6d68da0f6fdb54368fdbf6d40000e31c59
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4369b7edafe8da6dfb6bfa36801edafe6a4007b6bf436801edafe6a46dfb6bf43680001a3c003be319e29a900001a3c003edf8b4e01e7b7c55180038078b4e000e38c678a8da000068f
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655379717557) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36fd807b7c6238c76f880717ede3dbc0018000), (unpackWindows 9 3 5 0x51b4436803cdb46a90d3cd535200038000), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33084078304) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655379717557) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 15365283297
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa801c636007a00038d853e8000e36000a00718d852340002240f35000344400000000600f3500001807cd400006033350003444
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e08f350e31b51ccd438c6d466a40011b69000e01c6d466a78071b510000000c8040798003b2953e6000eca40000e31b51
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1410494104065) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xccd438da8fa799c636caa9a9000134d8f350e36a3e3cd408d9e8b33502367a201e600014380038003992000038da878079c636caa
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4000068f000e38c6768f3c8e319daccf238c676a6a78076a4e01e601c551a7998071546000e01da93a6a780119da
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441364182342) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e200440018000), (unpackWindows 11 3 5 0x199e4f3ccf3353e603ce6a7e66a3cd535200038000), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1410494104065) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441364182342) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 16645283297
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080788003a29000e01be9240000defa4901e4000df40009006f7d000000000600f1500001803c54000d0f00000003201
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a900001a3c078806f53e000e01d25180038def8d201e200014380038003892521a0000e0800000643820000f7d0e080000df491e
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1156285727618) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 9 3 5 0xf1521a78aa2a421a769ce739c0038000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1156285727618) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 18053283297
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c1c3333cc00043f0cfc00f000c3030c3c300c
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8fc1ff043c13307cc1cf04032
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc3bff2f03bcf2fcc8cf23fc830e
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f300fc0300fc0ff
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 18693283297
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c1c3333cc30043f0cfc00f000c3030c3c300c
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc38c0ef03800e3fcbff2c03830e
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 18949283297
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3333cc03330cc33303f0cfc00f000c3030c3c300c
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbfc10ccb3320f073c1c304cc1f304fc1
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00ccf0efc3bccef03830ef3c8ff2ffcb30e
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc03fc0fc0ff
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 20485283297
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a00038d83cd4000d110f3501af4443cd4d6bd110f3501ad7a000000000600f3500001803cd40035e80f3535ad7a0
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01c6d4407981afb2901e6d6beca4000000320101e8d6be36000a00718d80028d7c63600798003b29
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32750893272) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x798071546000e000e6480000e36a1e0000f8da8780004636382000038c6d440003e31b5100000190e08079800050e
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a90d6b5afe6a4000d6bf9a9006b5afc003be319da000e01da938003b5f6a4e000e38c676a6a4000068f
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32671470918) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996088657) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8c4718b5f100e2d6bc0d7b5ad035a00340018000), (unpackWindows 4 3 5 0x1e679a80038000), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32750893272) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32671470918) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996088657) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 21765283297
noncomputable def c57tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8ee01a366a03f201a366a096d0003466800381994a708f080035c8c0e5000332403ee80034064000000006001a2000006008e48000060082d00034668
noncomputable def c57tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x399ad9b108f091b39d4c96d29b3a6c00e991b35ad80e9a9b35ad882d11b3a6c096d11b3a6c03f219d366a03ee91b39cb43eea9b39cb482d29b3a6c0
noncomputable def c57tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9818728523424) c57tlll c57tllr
noncomputable def c57tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f0800ba0b93f041a350d1001c19938513ee800b5481001d9ad889900016cd2c39831c0033449000000308010e3400320210000ca52c39971c0033449
noncomputable def c57tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f091bd7d393eea9bd7d390e7d1b36d210e7e9b36d213ee91bd7d39971d1b360e1831e9b360e13f059d350d18f2d9d350d1831d1b360e1971e9b360e1
noncomputable def c57tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9838723813585) c57tlrl c57tlrr
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732293964) c57tll c57tlr
noncomputable def c57trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1c1902836001cca53e5a00016c41c1e831c000242e971c000242e0e34000100e001c0031a1200001840e0200012960e0200026960e020000c9c1c1e
noncomputable def c57trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f051bd8efa8f2d1bd8efa971c1a384f6831d9d384f6971d9d384f60e7c5aa82ea0e7debe82ea001d9b64c7e0e7c19974963f0400b8eaa831c1a384f6
noncomputable def c57trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7898742362) c57trll c57trlr
noncomputable def c57trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f059b0691e8f2d9b0691e971c5d0970a3f0419a691e8f2c19a691e831debe970a971debe970a8f2e9bd8efa0e7d1a891060e7e9a89106831c5d0970a
noncomputable def c57trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x75399d37acf85399d37acf84b8000160f75381a37acf85381a37acf0e7d9ad75368f2c00b8f42971d1a8712e831e9a8712e971e9a8712e7480000160f
noncomputable def c57trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9010063896878) c57trrl c57trrr
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4331101064954) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732941113) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x19d35b369bd46f69b346cd9ad32941a3066400b000c000), (unpackWindows 10 2 7 0x8f2e5c7831e3c23f04fba0e7c38d001c000), c57t⟩
theorem c57tlll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlll.values = true := by
  decide +kernel
theorem c57tllr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tllr.values = true := by
  decide +kernel
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9818728523424) c57tlll c57tllr (by decide +kernel) c57tlll_closed c57tllr_closed
theorem c57tlrl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlrl.values = true := by
  decide +kernel
theorem c57tlrr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlrr.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9838723813585) c57tlrl c57tlrr (by decide +kernel) c57tlrl_closed c57tlrr_closed
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732293964) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trll.values = true := by
  decide +kernel
theorem c57trlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trlr.values = true := by
  decide +kernel
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7898742362) c57trll c57trlr (by decide +kernel) c57trll_closed c57trlr_closed
theorem c57trrl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trrl.values = true := by
  decide +kernel
theorem c57trrr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trrr.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9010063896878) c57trrl c57trrr (by decide +kernel) c57trrl_closed c57trrr_closed
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4331101064954) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732941113) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 23173283297
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1c3333cc00043f0cfc00f000c3030c3c300c
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb03230cbc323f07fc1f3043c1cf04032
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03b3f23fcbff233cbcf2fcc80f2c3c83f2
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffffce000c03f333bccecc38f0efc38fce
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 23429283297
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bff2303bc0e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc00300fc0fff338fce3c3bf0e333bfce
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 23813283297
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01030700cc3333ccc3c03f000c303003c33f0
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3800ec038c0ecfc8ff233cbcf20fcbff2
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03300fc0fff338fce3c3bf0e333bfce
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 24069283297
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bff2303bc0e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03300fc0fff338fce3c3bf0e333bfce
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 24773283297
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x7001c33300ccc333cc0fc00f0c3c033000c3030ccc33f0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32ff073c13f04032f3070c13307f01cc04f0103043c1
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3b30e303800ec03bc0e3fc8cf2f3c8f320ccb332fccbff2
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03f0f0f3c30cfc303030ffcefc3bcce000f0c3
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 25413283297
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff04332cccb3c13307cc10f04fc1
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e0c3b30e3c3bff233cbcf23fcbc0e
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcfcc03f03ff0f3ff3803303cc3f3
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 2565315337
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ccc303f003c30f0cfc33303cc0c3000c3030f0c3f30
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040cd0f073c13f070c13304301cf300010307cc1
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2ccc8f32fcc8c32f0c80323337ccdc0c8332
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30fff3800fc03cf0efc3830effcbc0ecc3bcce
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15365315337
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0fcc00f0c3c0330ccc0c3000c3030f0c0f30
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f04f0103073cccc330cc30070c1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c8332ccc8ccd03370cdf334f32
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fff3803fc0fcf0efc3830ec03bc0ecc3bcce
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1285355337
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c0ccf0303c0ff30003c3c0f03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f33cfccf0333c30cf3c33ccccf0030cff0f3fc3c3f000fc0c3f003fc3cc0c
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c83cf200cc830cd0f3340f320ff04f3c103f0403c13c304fcc10cf04ffc1
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00c3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 2565355337
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c003f0f03c0ff30303c0ccf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfcc00307ccccf3c33c0ccf0f33c00cf3030cff0f0fc00ff0f3fc3c30c
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c103304fcc13cf04ffc1
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00c3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 3845355337
noncomputable def c68tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc3cc303f0c0f030000c0c030f00c0cc30
noncomputable def c68tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0c0f0f03c0ff303ccc0cf30f3cc000f0
noncomputable def c68tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c68tlll c68tllr
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x307c3ccf3f33c0ccf0c33cf0cf3333c00c33fc3cff0f0fc3ccf000fc0c3f003fc3cc0c
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c68tll c68tlr
noncomputable def c68trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff04f3c103f0403c13c3043cc13f30433c1
noncomputable def c68trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c830f2033c80f320c3343ccd00cc800f2
noncomputable def c68trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c68trll c68trlr
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cf3ce3ff38f0ce0fc38ff0e3f338f30e00c38330e0f0383ff20c038f00e3f0380f0e
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c68t⟩
theorem c68tlll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlll.values = true := by
  decide +kernel
theorem c68tllr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tllr.values = true := by
  decide +kernel
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c68tlll c68tllr (by decide +kernel) c68tlll_closed c68tllr_closed
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trll.values = true := by
  decide +kernel
theorem c68trlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trlr.values = true := by
  decide +kernel
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c68trll c68trlr (by decide +kernel) c68trll_closed c68trlr_closed
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 7685355337
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f0f0cc3cc303f0c0f030000c3c030030c0f330
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00c3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 8965355337
noncomputable def c70tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfcd4d6bda83f353daf6a0fcd401bda83f3535ed6a0fcd4f7b5a83f350daf6a0fcd4f6b5a83f350dad6a0fcd4d6b5a83f3500036a000000000600f150000180fcd401b5a83f350ded6a0
noncomputable def c70tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf150dad43c3c54d6b50f0f15000343c01e2d7a36a0078bde8da83c5401b50f0078b5a8da801e2f6a36a00788068da8fcd4d7bda83f353def6a001e236a36a00788de8da8
noncomputable def c70tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4343568725664) c70tlll c70tllr
noncomputable def c70tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8fec36b5fc23fb35ad7f001ec000dfc0f1535ef43c3c54f7bd0f23fb006d7f03c54f6bd0f0f150daf43c3c54d6bd0f0f153ded43c3c5437b50f0f1535ed43c3c5401bd0f0f150def43c
noncomputable def c70tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3def7f001ecf7bdfc000b35ef7f0002c37bdfc007b0def7f001ecd7bdfc0f1b0daf7f03c6cd6bdfc23fb3ded7f08fec37b5fc23fb35ed7f0002c01bdfc0f1b3daf7f0
noncomputable def c70tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2472623658992) c70tlrl c70tlrr
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036493968444) c70tll c70tlr
noncomputable def c70trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe01bf964f1f8dafe59000ed46e9163f9bdede29000e346e914003bd1ba458fe637b78a63f9b5ade298fe6f6b78a63f9806de290001ba608040788003e298fe636b78a63f9b5ede29
noncomputable def c70trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdfcb1e0000f7f2c7800380038920000f7f0e08078800050e000fba62248003bdefe5900000190e08078b5efe593c7ef6bf9640000defe590000f7bf9640005304382
noncomputable def c70trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039304162905) c70trll c70trlr
noncomputable def c70trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1f8d1b9d23c7ed46e748f1fb5bcb4e000ef7f2d18f1f8dbcb4e3c7ef6f2d38078b5ef53e01e2f7bd4f8078bdaf53e01e236bd4f8078b5af53e01e237bd4f8003807cb46
noncomputable def c70trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78b5fcb7e00008dd307c003b5ef8f28fe6f7a15b80038def8f2000ef7be3ca3f9bda856e8fe637a15ba3f98da856e01e28dd3f8a3f9806856e8fe6d6a15ba3f9b5e856e
noncomputable def c70trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039311944146) c70trrl c70trrr
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346928446) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 5 0x7a36d46c68dee9846e8f7bdaf78def7b5ed6bc6d7806f7bdad7b46f6bdad6b5a36b4036bde86bd037a1ed435a81b5001a00018000), (unpackWindows 5 3 5 0x1e3f8fe603c40038000), c70t⟩
theorem c70tlll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlll.values = true := by
  decide +kernel
theorem c70tllr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tllr.values = true := by
  decide +kernel
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4343568725664) c70tlll c70tllr (by decide +kernel) c70tlll_closed c70tllr_closed
theorem c70tlrl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlrl.values = true := by
  decide +kernel
theorem c70tlrr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlrr.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2472623658992) c70tlrl c70tlrr (by decide +kernel) c70tlrl_closed c70tlrr_closed
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036493968444) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trll.values = true := by
  decide +kernel
theorem c70trlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trlr.values = true := by
  decide +kernel
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039304162905) c70trll c70trlr (by decide +kernel) c70trll_closed c70trlr_closed
theorem c70trrl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trrl.values = true := by
  decide +kernel
theorem c70trrr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trrr.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039311944146) c70trrl c70trrr (by decide +kernel) c70trrl_closed c70trrr_closed
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346928446) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 10245355337
noncomputable def c71tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f33000cc0c330f0cc3cc303f0c0f030000c3c030fc0c3fc30
noncomputable def c71tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf000fc3c0f0033c0ccf0ffcc000f033cc3cf303fcc0c0f0
noncomputable def c71tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c71tlll c71tllr
noncomputable def c71tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccccf0f33c30cf3c33c0ccf3fc3c00cf0fc00ff033fc3cc0c
noncomputable def c71tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07fcc100f0433c1033043cc100304f0c1fc304fcc1
noncomputable def c71tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c71tlrl c71tlrr
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c71tll c71tlr
noncomputable def c71trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc833323f337fccd030c8f0cdfc337ffc10ff04ffc10c3343ccd
noncomputable def c71trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00efc038f3f20ffc8fff20f3c8fcf20fcc830f23c3c833f2
noncomputable def c71trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c71trll c71trlr
noncomputable def c71trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0effc3bf30e03c383f0e00c38330e0f038fc0eff038f30e
noncomputable def c71trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3fffce00c3c330f3cf3bf3cefc338fcceff338ffce
noncomputable def c71trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c71trrl c71trrr
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c71t⟩
theorem c71tlll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlll.values = true := by
  decide +kernel
theorem c71tllr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tllr.values = true := by
  decide +kernel
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c71tlll c71tllr (by decide +kernel) c71tlll_closed c71tllr_closed
theorem c71tlrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrl.values = true := by
  decide +kernel
theorem c71tlrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrr.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c71tlrl c71tlrr (by decide +kernel) c71tlrl_closed c71tlrr_closed
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trll.values = true := by
  decide +kernel
theorem c71trlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trlr.values = true := by
  decide +kernel
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c71trll c71trlr (by decide +kernel) c71trll_closed c71trlr_closed
theorem c71trrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrl.values = true := by
  decide +kernel
theorem c71trrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrr.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c71trrl c71trrr (by decide +kernel) c71trrl_closed c71trrr_closed
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c72M : Machine 4 := unpackMachine4 15365355337
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0033c0ccf0303c0ff30003c3c0f03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f3000c1f3333cf0cf0333c3ccf3033cff0f00300ff030fc3c3f033fc3c30c
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf203cc830f20f334ffc10c334033203f0433c13cf04fcc13c3043cc100f043fc1
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff38033f3f338ff0e3c338f3ce03c38330e3cc38fc0e0ffc8f00e00c383f0e
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16645355337
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 20485355337
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0f03c0ff30303c00cf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c83cf200cc830cd0f3340f320ff04f3c103f0403c13c304fcc10cf04ffc1
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 21765355337
noncomputable def c75tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c003f0f03c0ff30303c0ccf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c75tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfcc00307ccccf3c33c0ccf0f33c00cf3030cff0f0fc00ff0f3fc3c30c
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c75tll c75tlr
noncomputable def c75trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c103304fcc13cf04ffc1
noncomputable def c75trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c75tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c75trl c75trr
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c75t⟩
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tll.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlr.values = true := by
  decide +kernel
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75trl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trl.values = true := by
  decide +kernel
theorem c75trr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trr.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c75trl c75trr (by decide +kernel) c75trl_closed c75trr_closed
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 23045355337
noncomputable def c76tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c003f0f03c0ff30303c0ccf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c76tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfcc00307ccccf3c33c0ccf0f33c00cf3030cff0f0fc00ff0f3fc3c30c
noncomputable def c76tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c76tll c76tlr
noncomputable def c76trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf20f3c80f320f33403320c3c83fc13ff04f3c13f30433c103f0430cd
noncomputable def c76trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c76tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c76trl c76trr
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c76t⟩
theorem c76tll_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tll.values = true := by
  decide +kernel
theorem c76tlr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlr.values = true := by
  decide +kernel
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c76tll c76tlr (by decide +kernel) c76tll_closed c76tlr_closed
theorem c76trl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trl.values = true := by
  decide +kernel
theorem c76trr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trr.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c76trl c76trr (by decide +kernel) c76trl_closed c76trr_closed
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2565395337
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc3f3003c30f0f0c333000c303030c0f30
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1c007301cc330cccf300c1
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c83323ccbf32f3f4c32ff040fd33f7c32
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ffce303fc0f3c3bf0effcbc0e0c3bcce
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 15365395337
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f3003c30f0f0c333000c303030c0f30
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c133073ccc03330cc333c01
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0cc8cf23fc8cfd3f07fc103f7cfd
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcce0c38f0efc3bfce
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1285435337
noncomputable def c79tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f0f0cc0fc3000cc0f030000c3c030f30c0f330
noncomputable def c79tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3333c3ccf0333cf0c003300cccf3033cff0f00300ff030fc3c3f033fc3c30c
noncomputable def c79tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c79tll c79tlr
noncomputable def c79trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc830f20f3f4ffc10c3f4033203f0433c13cf040cc100304f0c13f3043fc1
noncomputable def c79trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3803cf3f338ff0e3c338f3ce03c38330e3cc38f00e0cfc83ff23f0383f0e
noncomputable def c79tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c79trl c79trr
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c79t⟩
theorem c79tll_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tll.values = true := by
  decide +kernel
theorem c79tlr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tlr.values = true := by
  decide +kernel
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c79tll c79tlr (by decide +kernel) c79tll_closed c79tlr_closed
theorem c79trl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trl.values = true := by
  decide +kernel
theorem c79trr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trr.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c79trl c79trr (by decide +kernel) c79trl_closed c79trr_closed
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3845435337
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333c3ccf0303c3cf303fcc3c0f0f0cc3cc303f0c0f030000c3c030030c0f330
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ccf0333cccc03c30030cf0c33cf0c03030000cf0030cff0f0fc00ff0f3fc3cc0c
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f20c3c83cf200cc830fd0f3f40f320ff04f3c103f04fcc100304f0c10cf04ffc1
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3803cf3f338f0ce03338f3ce3fc380f0e0fc38330e3c038fc0e3cc3800ce
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 7685435337
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f03ccc0fc30f0cc0f030000c3c030f30c00f30
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c83cf200cc830fd0f3f40f320ff04f3c103f04fcc13c3040cc10cf04ffc1
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00f3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 10245435337
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00f3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 14085435337
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f0f0cc3cc303f0c0f030000c3c030030c0f330
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33303cccf0333c30cf3c3030ccf3033cff0f00300ff030fc3c3f033fc0030c
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc830f20f3f4ffc10c3f4033203f0433c13cf04f0c1f3f3000c13f3043fc1
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3803ff3f338ff0e3c338f3ce03c38330e3cc38f00e0cfc83ff23f0383f0e
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15365435337
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00ffcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 20485435337
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00ffcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 21765435337
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00ffcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 2821283397
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26738000382dcce0000e080000e31b5101e6000eca40038071b5139ce0000e0800a00718d8c3980000804f35000344400000000600f35000018001e8000e3600000003201
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf3c000372301e601a30ac0038e319da01e601c55180038076a4e9e1c000183c0038003992000038da878079800050e00000190e080004636382c3b6000264a7870004db2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042659603330) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x30ed9e7876e603ce7876e6799ce739c0038000), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042659603330) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 7941283397
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccfc300ccc300f0c3c033000c3030ccc03f0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20ccb3323ccb3c13f07cc1c304cc10f07fc1
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc03f33bfce000f30e3c3bc0e3fcbff20c3bf0e
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfcf0c00f0c3c0c3c30cf030c0f303fc0c3c3
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15621283397
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3201000f300003b29dcf14000718d800014000718d83cf14000718d89e1cd00000201000f4000038d801e6a000034449ee6a00003444c6e6a00000180000000000018001e6a000001809e1dc000008909e374000038d8
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7000039920000000e36a1e000001c636382dcf0e00011b710000000064382000f30000050e01e7800e31b519ee7800e31b51dcf1b00071b510000700071b513cf1b00071b510000000e31b513cf0e00011b71
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2783357851155241) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xdcf1b000119da0000700e319dadcf1b00076a4e0000700076a4e3cf1b00076a4e3cf1b000119da000f3000715463cf73000715469ee7800236dbadcf0e00004e3601e7800236dba9e37300000546dcf7300071546
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3cf7300068c2bdcf7300068c2b9ee7800003723dcf0e0000068f01e7800003723000f300068c2b01e7800e36a6e9ee7800e36a6e3cf731c636de29ee7b00e319da000f31c636de2dcf731c636de23cf0e0000068f
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33513644693978) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1072083966643766) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0xe3100071000110000300000), (unpackWindows 14 4 5 0xdcf1b3cf1b9ee7b01e7b9ee7801e789e373dcf733cf73000f3dcf0e3cf0e0000700000), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2783357851155241) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 3) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 3) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33513644693978) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 3) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1072083966643766) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 20741283397
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38f0efc3bccef03830ef3c8ff2ffcb30e
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c300fc0ff3c0ff03c00cc03f00f0c3
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1669283397
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070cc3033c0ccc333cc
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 2949283397
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03330c003300c30330f00fc333000c303003c33f0
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff04cc1f3043c10c07301cf30001c0040c1
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3bcf23fcbff23ccbf3230cbc320cc8cf2
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cf03fc0c00f000cc03fc3bcceff3bc03
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 4229283397
noncomputable def c93tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0c0f0f03c3c330000c3c030f30c3cf30
noncomputable def c93tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc30ff033fc3c3f000fc303f030fc00ff0
noncomputable def c93tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c93tllll c93tlllr
noncomputable def c93tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x307c3ccf3f33c0ccf0c33cf0cf3330fc0c0f0333c0cfc030300ccc030f00cf3033fc0c
noncomputable def c93tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c93tlll c93tllr
noncomputable def c93tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf07fcc13c307f0c13f30433c1
noncomputable def c93tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8ffc1fff043fc1c3f04cfc1f3f073fc1
noncomputable def c93tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c93tlrll c93tlrlr
noncomputable def c93tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccbfc3200ccb3c32f30c83c323f0cb0c32fc0c80c32cc0c8c032f00c830323c0c8cc32
noncomputable def c93tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c93tlrl c93tlrr
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c93tll c93tlr
noncomputable def c93trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc80f32c3cc8f332f0cc83332ccccbf332
noncomputable def c93trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cb30f23c3cbff320fccb3f323fcc830f2
noncomputable def c93trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c93trlll c93trllr
noncomputable def c93trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc38fc0eff038f00e3ffcbfff2fc0383ff23cfcbf3f20cfcb3cf23f3cbfcf2ccfcb3ff2
noncomputable def c93trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c93trll c93trlr
noncomputable def c93trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3bcf0e0fc3b0f0e3cc3bf30e03c38cf0e
noncomputable def c93trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff38f3cefcf38fcceffc38f0cefc33bfcce
noncomputable def c93trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c93trrll c93trrlr
noncomputable def c93trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03f300f3c03fc00fc003cc00f0c03fff03fcc0cff03ff00cf003fc00cfc033cc0c000f
noncomputable def c93trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c93trrl c93trrr
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c93t⟩
theorem c93tllll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllll.values = true := by
  decide +kernel
theorem c93tlllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlllr.values = true := by
  decide +kernel
theorem c93tlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c93tllll c93tlllr (by decide +kernel) c93tllll_closed c93tlllr_closed
theorem c93tllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllr.values = true := by
  decide +kernel
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c93tlll c93tllr (by decide +kernel) c93tlll_closed c93tllr_closed
theorem c93tlrll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrll.values = true := by
  decide +kernel
theorem c93tlrlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrlr.values = true := by
  decide +kernel
theorem c93tlrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c93tlrll c93tlrlr (by decide +kernel) c93tlrll_closed c93tlrlr_closed
theorem c93tlrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrr.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c93tlrl c93tlrr (by decide +kernel) c93tlrl_closed c93tlrr_closed
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlll.values = true := by
  decide +kernel
theorem c93trllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trllr.values = true := by
  decide +kernel
theorem c93trll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c93trlll c93trllr (by decide +kernel) c93trlll_closed c93trllr_closed
theorem c93trlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlr.values = true := by
  decide +kernel
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c93trll c93trlr (by decide +kernel) c93trll_closed c93trlr_closed
theorem c93trrll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrll.values = true := by
  decide +kernel
theorem c93trrlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrlr.values = true := by
  decide +kernel
theorem c93trrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c93trrll c93trrlr (by decide +kernel) c93trrll_closed c93trrlr_closed
theorem c93trrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrr.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c93trrl c93trrr (by decide +kernel) c93trrl_closed c93trrr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 5509283397
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c13f307cfccf3333c3cc00307c30cf3c33cc0cf0030300c0f033c0cc
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc38f30e3c03833f20ffc8fc0e0c3c8033203cc83fc13cf040fc13ff043cf2
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff030003cfc033c00c0c033cc0cf3ce3ff38f0ce0fc38ff0e3f3380003
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 8069283397
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 10629283397
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c83c13f07fc10304cc1cc330cccf33cc1
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3bff20038c0e33cbcf20cc8f32fcc8ff2
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cf03fc0c00f000cc03fc3bcceff3bc03
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 11909283397
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 15749283397
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f010304cc13007c01cc330cccf30f01
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e33c8ff23f07fc10cc800e
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff0300fcc3f300fc03f33bfce000cf03
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 17029283397
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f0003300c03c30f000c3030ccc03f0
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83c13f07fc10304cc1cc330cccf33cc1
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c99tll c99tlr
noncomputable def c99trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2f03830e33cbcf20cc8f32fcc8ff2
noncomputable def c99trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff0300fcc3f300fc03f33bfce000cf03
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trl.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trr.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 18309283397
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf03000cc03f00ff03
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 20869283397
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0333f0003300c03c30f000c3030ccc03f0
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c1f3333cc03330cc33300c1
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffc0c03ff00c3033c0cc3f
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 22149283397
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f003fc003f0333c3ccf030fc3cf30303c3cc30000c3c030f0cc3c0f0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc13c307c3ccf0333ccccf3f303c0cf0c30300cf3fc3c00cf3033cf0c
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e3f03833f20c3c83cf20ffc8ffc100cc80fc10cf04f3c10ff040f32
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03000fcfc033ff38f0033cc0cf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 23429283397
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f0003300c03c30f000c3030ccc03f0
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cf300c10c3330cc330cc1
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338f0efc380ce303bc0e03c8cf23fc830e
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffc0c03f30ffc03ff38003300cf03
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 24709283397
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233c83c13f07fc10304cc1cc330cccf33cc1
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0c003300fc03fc3bccef03830e3c3bfce
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0c03f30fccff
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c105M : Machine 4 := unpackMachine4 453411397
noncomputable def c105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x74cc2a144a441d3303451291074cc45144a441d3321451291074cc0000ca440000000000c0074cc0000030000000a799587074cc00344a44
noncomputable def c105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x769145145c001da0d14517000069145145c0001a003451701d33112a1291074cc84a84a4400768000345c0001a0d145170
noncomputable def c105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128419734506052) c105tlll c105tllr
noncomputable def c105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x233d48512a1788cf5000ca85e233d40d12a1788cf51144a85e138da44a851700076a145145c074da2a1451704e36832a145c138da84a85170
noncomputable def c105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4e33d12a17144000784a7994d4e33c32a1714400070ca7994d00000000310040000656204010074c000370c4000744a7994d
noncomputable def c105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 619936285368696) c105tlrl c105tlrr
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 113901850992) c105tll c105tlr
noncomputable def c105trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x451707021d38ca85171a40000003107020000162041c08000745145c690001c00d171a400000d145c6900001145171a401d385145c69
noncomputable def c105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74c3451311874e32a171a3e0074c00d13118000045171a1e0001c00034c4800076562131200000345c687801d37995a322
noncomputable def c105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2005749730318) c105trll c105trlr
noncomputable def c105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x70d1453724e33c329e519938cf44a794664e33e129e5198000745171a4e0074e1451311801d32a144c460001c00dc693874e329e64f5a
noncomputable def c105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74ca84a78cc01d345129e330074e144a78cc01d300329e330001e14514dc801d385171a8e00001e656200c01d30d129e33
noncomputable def c105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31223731058) c105trrl c105trrr
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2006908685382) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 343938911722577) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x212a144a8432a184a79129e0ca78a79979958a8518514514510d14400d12a12a144a45128344a0032995880000c0000), (unpackWindows 5 3 6 0x74e30074d38cf0001c0000), c105t⟩
theorem c105tlll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlll.values = true := by
  decide +kernel
theorem c105tllr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tllr.values = true := by
  decide +kernel
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128419734506052) c105tlll c105tllr (by decide +kernel) c105tlll_closed c105tllr_closed
theorem c105tlrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrl.values = true := by
  decide +kernel
theorem c105tlrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrr.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 619936285368696) c105tlrl c105tlrr (by decide +kernel) c105tlrl_closed c105tlrr_closed
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 113901850992) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trll.values = true := by
  decide +kernel
theorem c105trlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trlr.values = true := by
  decide +kernel
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2005749730318) c105trll c105trlr (by decide +kernel) c105trll_closed c105trlr_closed
theorem c105trrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrl.values = true := by
  decide +kernel
theorem c105trrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrr.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31223731058) c105trrl c105trrr (by decide +kernel) c105trrl_closed c105trrr_closed
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2006908685382) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 343938911722577) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 8261283397
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 21061283397
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c13333ccccf30cc1
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fcceff380030c38f0e33c8ff2f03bf0e
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f0c0cf03fc0cc3f
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 3461283397
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26738000382dcce0000e080000e31b5101e6000eca40038071b5139ce0000e0800a00718d8cbd80000804f35000344400000000600f35000018001e8000e3600000003201
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf3c80037a301e601a32ac0038e319da01e601c55180038076a4e9e5e000183c0038003992000038da878079800050e00000190e080004636382cbf6000264a7978004db2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2180098556802) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x32fd9e797ee603ce797ee6799ce739c0038000), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2180098556802) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 8581283397
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0333f0003300c03c30f000c3030ccc03f0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cf300c13c33f0cc330cc1
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcceff380330c38f0e33c8ff2f03bf0e
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccfffcc00f3ccff33f3ccc0f
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 21381283397
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc10ccbcc10f04fc1ff300c1f3333cc3f30cc1
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccffce30cfc333c3bf0e3fcbc0e0c3bcce
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffcfc3f33cfcf33fcc33f
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 2309283397
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccc330cccf3300c1
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cf3330cfc330ccff33
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 3589283397
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f07cc10f073c103070c13333ccccf30cc1
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2f03830e33cbcf20cc8f32fcc8ff2
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff330c3cf0ff0cc333f33bfce30ccf33
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 4869283397
noncomputable def c113tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0c330f0cc0cc30000c0c030f00c3cc30
noncomputable def c113tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc3ccf000fc00cf0003c0c0f0f03c0ccf0
noncomputable def c113tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c113tlll c113tllr
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c30400c10c307c3ccf33303cccf3f33c0ccf0c33cf0cf00300ff033fc3cff0f303030cc
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c113tll c113tlr
noncomputable def c113trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc83fc13ff04f3c13f30403c10cf040fc1
noncomputable def c113trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0383ff20c0383cf2003c830f2033c833f2
noncomputable def c113trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c113trll c113trlr
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cf3333fcccf0333cf38ffce3f0ccf0ce0fc38ff0e3cc38fc0e00c38330e03c38fcce
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c113t⟩
theorem c113tlll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlll.values = true := by
  decide +kernel
theorem c113tllr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tllr.values = true := by
  decide +kernel
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c113tlll c113tllr (by decide +kernel) c113tlll_closed c113tllr_closed
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trll.values = true := by
  decide +kernel
theorem c113trlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trlr.values = true := by
  decide +kernel
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c113trll c113trlr (by decide +kernel) c113trll_closed c113trlr_closed
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 6149283397
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c13f307cfcc0f333c3cc00307c0cc0c333c30cf0033cc0cf3c33cccc
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc38f30e3c03833f20ffc8fc0e0c3c8033203cc83fc13cf040fc13ff043cf2
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf300c3cff333f0ccf333003ccf3ce3ff38f0ce0fc38ff0e3f338f033
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 8709283397
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0333f0003300c03c30f000c3030ccc03f0
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c1f3333cc03330cc33300c1
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccc00ff0cc3333cccc0f
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 9989283397
noncomputable def c116tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x84f78d351348213de44d44d2084f7800d1348213de35134d2084f79144d348213de0cd44d2084f79134d348213de0cd34d2084f78d34d348213de0000cd200000000000c0074ca0000030084f7800cd348213de0d134d20
noncomputable def c116tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x74ca0cd448441d328d351211074ca451348441d328344d211074ca351348441d32800d1211074ca0cd348441d328d34d211074ca0000c84484f78d451348213de45144d201d32800cd211074ca44d34844
noncomputable def c116tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584794376523040) c116tlll c116tllr
noncomputable def c116tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4e158d44d45a13856451351684e159134d45a138560cd351684e158d34d45a138560d13516800758000345a000073487544c0001d121d513074ca451448441d3283451211074ca351448440001c321d5131385600335168
noncomputable def c116tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d30000da290001c00d1696400000000c40100059145145a001d64514516800001d518100401d60d14516800058d45145a074d644d451681d358335145a074d634d4516800058345145a001d635145168
noncomputable def c116tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94492709224) c116tlrl c116tlrr
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128412086978628) c116tll c116tlr
noncomputable def c116trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4e13d144d69e40000003107024e13c344d69e5384f34d35a794e13d134d69e5384f35135a794e13c00cd69e4000045145a590001d1451696400000d145a591d384d351696474e144d45a590074cd4516965384f0cd35a79
noncomputable def c116trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d334d44a460074d1351291801d300344a461d384d35a58f874e144d6963e0074c3351291800000d16961e00001145a587800070000d31200001145a1c0801d300000a0e0001dd5184c4874e10cd6963e
noncomputable def c116trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1367410434) c116trll c116trlr
noncomputable def c116trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1384f00321e764e13c334879d800073514536a0074c8754858800070d14536a0001d14514da874e10c874f521d384d21d3d4800070036964e0074cd451291801d345144a460001d145a593874e144874f52
noncomputable def c116trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d335121d2b0074d144874ac01d344d21d2b0074c334874ac01d334d21d2b0074c344874ac01d335169686000008754607d384f35121e764e13d134879d9384f0d121e764e13d144879d801d300321d2b
noncomputable def c116trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 343387816468086) c116trrl c116trrr
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2005969160774) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128509931706969) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 6 0x44874d21d0c875d51821d51145135144345144d44d3510cd4400d145134d44d0d135134d34d34334d00335144835120344844d20d3480cd2000c80000c0000), (unpackWindows 5 3 6 0x74e10074d384f0001c0000), c116t⟩
theorem c116tlll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlll.values = true := by
  decide +kernel
theorem c116tllr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tllr.values = true := by
  decide +kernel
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584794376523040) c116tlll c116tllr (by decide +kernel) c116tlll_closed c116tllr_closed
theorem c116tlrl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlrl.values = true := by
  decide +kernel
theorem c116tlrr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlrr.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94492709224) c116tlrl c116tlrr (by decide +kernel) c116tlrl_closed c116tlrr_closed
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128412086978628) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trll.values = true := by
  decide +kernel
theorem c116trlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trlr.values = true := by
  decide +kernel
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1367410434) c116trll c116trlr (by decide +kernel) c116trll_closed c116trlr_closed
theorem c116trrl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trrl.values = true := by
  decide +kernel
theorem c116trrr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trrr.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 343387816468086) c116trrl c116trrr (by decide +kernel) c116trrl_closed c116trrr_closed
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2005969160774) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128509931706969) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 11269283397
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03303f0cfc300cccc00f000c30300cc30f0
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c83c13f07fc10304cc13333ccccf33cc1
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3bff20038c0e33cbcf20cc8f32fcc8ff2
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cf33fccc30f30cfc33fc3bcceff38333
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 12549283397
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c13333ccccf30cc1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcceff380330c38f0e33c8ff2f03bf0e
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0cccf33fcccc0f
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 16389283397
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccc330cccf3300c1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3330cfc330ccff33
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 17669283397
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f073ccc330cccf3300c1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38ff20cc8cf2f3cbff2
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccc33f3cfc333ff38c33f0ccf33
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18949283397
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13f33fccf3303cccf300c1
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffff30cfcf3f33cfcf30cccf33fcccff3
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 21509283397
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccc330cccf3300c1
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3330cfc330ccff33
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 22789283397
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c103307cfcc0f333c3cc00307c0cc0c333c30cf0033cc0cf3c33cccc
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e3f03833f20c3c83cf20ffc8ffc100cc80fc10cf04f3c10ff040f32
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3300cfcfc333ff38f0333ccccf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 24069283397
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccc333f0003300c03c30f000c3030ccc03f0
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cf300c1c330cccf330cc1
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c124tll c124tlr
noncomputable def c124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338f0efc380ce303bc0e03c8cf23fc830e
noncomputable def c124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333ff3803330ccf33
noncomputable def c124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c124trl c124trr
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124trl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trl.values = true := by
  decide +kernel
theorem c124trr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trr.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c124trl c124trr (by decide +kernel) c124trl_closed c124trr_closed
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 25349283397
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fc1ff043323307cc1f3333cc03043c1
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc33f0cc333fc3bccef03830e3c3bfce
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1093331397
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc10cf0400c1f0f33cfcc3c307cf0cf0330030cf0033cc0cf0c33cccc
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c126tll c126tlr
noncomputable def c126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e3f03833f20c3c83cf20ffc83ccd00cc8ffc103f043fc10c3340f32
noncomputable def c126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fccc0c333ff38f0333f0ccf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1093411397
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc13f30400c1f0f33cfcc3c307c0ccf3333c30cf0033cc0cf3c3003cc
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c038fc0e0cfc830f20f3c83ff200cc830fd0f3f43fc13cf040fc13ff040f32
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccfc333ff38f0333ccccf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 8901283397
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f040c13307cc1fc330cc0c3330c3c333cc
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f033cccf0fcc00f3ccff3303ccc0f
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 21701283397
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13f33fccf3303cccf300c1
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff0fcc33f3ccff3303ccf3f
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 2565315437
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f040010304ffcf3f33fcfff30c1
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8032c0c8ccd03370cdf334c32
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ffc3bcceff3830ecc3bff2f3c8ff2f038f0e
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 15365315437
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff0c01f3f33fc3ff00c1
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8ff23ccbf3233cbccd0ccb0cdff040cd3337332
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fff0ef33bfce0c3b30e003b00ef038f0e
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 2565355437
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c01c638373500034c401ec000e3815db00038e0ecd400006026a4800048c0000000060149480001803cd40000600f3500034c4
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcd438c71666ae8071c59000038c7164f350e31c595766000f0a66a70003a310000000c8066a4800362501e6000f0a40038071c59
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657243044064) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e601c551a7b9c638daa3cd401d3aeb7350074eba000e000e6480000e38b1e000118e0e08079800050e57660001438079c638daa
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcd401b1c9cf350e38b76dcd438e2dd8f35006c727000e38c6788f3d8e319e2000e01e2d3a6ae8078b4e9aba000e74b73d8e319e2
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729854833990) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1357773d9e7b57673dcc079ee6a3cd535240038000), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657243044064) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729854833990) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 7685355437
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xa24930e755581d328e75685a001d354c39d281d3280003251074ca7568494400001d59a0c0132890000090c0000000000c00a249000003001d32800000c0001d30cc39d28
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x74dd5a178a532890000cc254ca24e755309401d30000de294ca24e756261000000000c4010006000d145e000185a14517800761d5a145e0000059a0c401
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2027224617336) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x70000d3120001d66834c480000451787020074c0000283801d375668a0e0001d685179840000003107020001c00d1798400000d145e610000214517984000068310702
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d329d54c389c00078514537a00000e756687c74ca00330e270001c00de613800075a17984e00002145e607801d300344a460074d6851291800070d14537a
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219650078) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30885238349) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x75684c39d75668e75639d55685185144345100345530e0cc39d54c0033166830000c0000), (unpackWindows 5 3 6 0x1d31d32932890001c0000), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2027224617336) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219650078) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30885238349) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 16645355437
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c01c638373500034c401ec000e3814fb00038e07d5400006026a4800048c0000000060149480001803cd40000600f3500034c4
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37350e31c719a9e01c71640000e31c593cd438c71c54fa8003c290000000c8066a4800362501e6000f0a40038071c59
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658048350432) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf350e38e3e01e718e36aa7b9c638daa9a9e000eac80038003992000118e0e08079800050e53ea00014380000e38b1e
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3735006c7a73cf638c678b73d8e319e23cd401b1e9e6a78078b5601e601c551a7b98071546000e01e2d380038e319e2
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3793813212734) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1b9ecf3da9f59ee603ce6a7ee6a3cd535240038000), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658048350432) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3793813212734) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 21765355437
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a48eacdbc9a935ab36f149d8eb5ab052775ad6ac26a4806cdbc9a92000123149d8003ab00000000060149480001803cd4000060149d8075ab0
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x798003c2901e6363f0a400b31f18e00000000c8066a4800362501ec363e38007b558f8e03cd4363d310f35558f4c401ec000e38000b00718e0
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019243716) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79800050e000e000e64a6a4d6b566d00000190e0800046383820000f8c71666a4807566d000e01c7164003b1f1c59000038c71666a48eb566d
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cd55ab1e9c003be319e23cd401b1e9cf350eac7a7000e01e2d38003b1f8b4e0000f8e2c78079807154601e6c7c55180038e319e2
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14912286) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32704625705) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5a8eb500eaf8c4718b1f100e3563c6c7d6ac1d5801b00018000), (unpackWindows 5 3 5 0xf33cd535240038000), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019243716) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14912286) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32704625705) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2565395437
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff3001f3f33fc3ff00c1
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20ccb3323ccbcfd30cb0fdff040fd33f7c32
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ff0ef33bfce0c3b30e3fcbff2f038f0e
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 15365395437
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff3c01f3f33fc3ff00c1
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb3323ccbf3233f7cfdff040fdc3f4332
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fff0ef33bfce0c3b30effc8c0ef038f0e
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1285435437
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53aa000da9400000032019a92000da9407b00038e0739c000ead0f3500034c4002c01c63826a70003ab453aa0001231cea800048c3cd40000600000000018052520000601d5480001809a9200012314e70003ab4
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ce7006d7579a9c01b5d5d4e7006d757000e38c67880798071546000e01e2d38f35006d727000e000e648000463838201e600014380000e31c5901e6000f0a40038071c5900000190e080000e38b1e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987093477029) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1ceaa9d501e6e7394e74d4e3cd535240038000), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987093477029) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c139M : Machine 4 := unpackMachine4 7685435437
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x754a0000c94c1d529f663253095c93e33e3400075633d07ca095c90033e34028934f8cf8d0152890000090c54a2633d03490754a000003000000000000c00a2490000030000001f65c0c0001d50cf41f28
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x92570cf8cf252495e33e33c94000065c0c40154a2507d9263000000000c40154a2400033c94001a0034d3800006998d34e0092578cf4097c1d52907d98dc092570cf4097c0076800034e0001da7d98d380
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 178435440236388) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d57d970a0e0001c0003544800004d3807020000000c41c08000070310702007540000283800000d34e0690000234d381a400073d07d95500755f66380a552898cf8cf350001c00d381a400076634e069
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d528f8cf409ca2493e33d05f0001e34d35608000041f65c1f1d52800cf409c000700381a560001d98e0695801d50034ca4e0000034e0687800008d381a1e0075598d3293800070d34d582
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31771907346) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339719209) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x1f6638cf8c33e33d07df65c41f6598d38d34c34d30034e33d00cf40f8cf0033d97030000c0000), (unpackWindows 7 3 6 0x925700754754a54a24a2490001c0000), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 178435440236388) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31771907346) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339719209) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 14085435437
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53ea000da9400000032019a92000da9407b00038e07bde000ead0f3500034c4002c01c63826a78003ab453ea0001231efa800048c3cd40000600000000018052520000601f5480001809a9200012314f78003ab4
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7806d7d79a9e01b5f5d4f7806d7d7000e38c67880798071546000e01e2d38f35006d7a7000e000e648000463838201e600014380000e31c5901e6000f0a40038071c5900000190e080000e38b1e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128827397797) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1efaa9f501e6f7bd4f7cd4f3cd535240038000), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128827397797) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 15365435437
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a9e000ead66ad8003ad50000000c8066a480036a501e6000f0a4f3500034c401ec000e380f3500001800000000060149480001809a92000123000b00718e0
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3cd401d76fcf350075def000e01e2d380038e319e23cd401b5e9c0038003992000038e2c780004638382000038c7164000006438201e600014380798071546
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939990105) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 5 3 5 0xf33cd535240038000), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939990105) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 20485435437
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1724d0033e34434d8c00035cf235c90033e34424d8c00035cf001d50cf45f285c98c00035cf0a3630000d73c2635c0000243000007d97430054a240000243235c9000003000000000000c00a249000003001d52800000c00d8d70000090c
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x54a3433d13630934d0cf44d8c1d52833d13630001a0034d3808d72433d13631724d0cf44d8c2a35c33d125f152a33d17d7641d52917d98dd0d34d0033e34424d3400cf8d10a34d0033e3441d5280003253001da0000d380
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372240523977540) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d0c41c0800004d3807020000034d381a400073d17d9550001c00d381a40000003107023635c00033c9498d70000cf252a35c00033c94000065d0c40134d3433d1363000000000c40154a2400033c9401d50000e029
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x28d8c00cf457cd3630033d15f54a8c00cf457c754a0033d1275c98c00cf457c93630033d15f0001c34d3560801d50034ca4e0001c00e06958000765d0d51200755f65d283800070000d5120000034e06878000045f65d1f
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339664398) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 179551325146508) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x3d17df65d45f6434d30034c33d10033d97430000c0000), (unpackWindows 19 3 6 0xd36328d8c936354a8d72633635ca8d72635c01d534d34a34d24d35528d5c934754a8d72552890001c0000), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372240523977540) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339664398) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 179551325146508) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 21765435437
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13ba806ddbcdd76f6bead26a4806ddbcdd7636bead375d8003ab4527636bead149dbdafab4aeea00012326a4800048c4eea000123375480001800000000060149480001803cd4000060149d8003ab4
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bba80036a59a92000da953ba80036a5002cd7c638007b3daf8e0002c01c6380000000320101ec000e380f350daf4c43cd4f6bd312bbab5eddbc9a92d7b76f13bab5eddbc3cd4000d31007b0daf8e0
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005001162172) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x79800050e00000190e0800046383824eeaf6bdbb6bba8daf6ed9a92f6bdbb6bbabdaf6ed9a9236bdbb40000e31c590000f8c71640038071c5901e636bf0a4079bdafc29000ed7c71653ba8daf6ed
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5276d7b5f5f75db5ed7d7527601b5f5cf35006d7a73cd4d7b5e9f75d806d7d7000e38c67880038078b4e000ed7e2d380798071546000038e2c780003e38b1e01e6d7c5518003be319e2
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538834) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614923305) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f188e316be201c5ed78daf6bda01b40018000), (unpackWindows 9 3 5 0x6ebb52775dd53ba80f33cd535240038000), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005001162172) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538834) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614923305) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 23045435437
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef8000ead37ca800048c9ef8000ead0f350000180000000006014948000180e55200006026a4800048c
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x38c71640798003c29000e01c71666a480036a501ec000e38000b00718e00000000c8077ca80036a5
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019243716) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef601b78f8f3d806de3e9ef601b78f80000e38b1e000118e0e08079800050e000e000e6480798dafdaa
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef801b5f5cf35006d7a79ef801b5f5e7bd8dafdf2000e01e2d380038e319e23cf636bf7cb7bd8dafdf2
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e201b40018000), (unpackWindows 11 3 5 0x1bdf27be6f7b9ef679ef7ca80f33cd535240038000), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019243716) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 133315457
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b519b9600018340798003b39000038c6d4400a00718d85b100000804f3700035c400000000600f37000018001e8000e3600000003201
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6769cb6000040372d800132880798071746000e01da9396cc8000992000e000e648000463638266660000e08000006438201e60001c380000e36a1e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb66599980f33cdce5b26e5e66799ce739c0038000), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 197315457
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72d8000100c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e620e0000e096c4000038200000190e080038003992
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1130515923842) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72d9372d6c4310741ce739c0038000), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1130515923842) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 261315457
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72d8000100d08400004036210000100d6c4000040301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b26e5ad88621084200038000), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 517315457
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0b673800038201e6000f0e40038071c59000038c716400b00718e00000000c804f3700035c400000000600f37000018001ec000e3826e5800060d
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6789cb600004039b960022ac80798071746000e01e2d380038003992000038e2c7800046383825d760000e08000006438201e60001c39cba8000da2
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3003121664898) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x175db97501e679ba6e5d767d9ce739c0038000), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3003121664898) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 837315457
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72d8000120c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e624e0000e096c4800038200000190e080038003992
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267954877314) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72d9372d6c4b12749ce739c0038000), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267954877314) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 901315457
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72d8000120d29480004836252000120d6c4800048301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b26e5ad89625294a40038000), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1157315457
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc00739e801f0000e7a1cbc00039e8aba001ce7a0f5700035cc00000000600f5700001805dfc0000603b5700035cc
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72ee000f5e6ae58073d61000039cf587b570e73d41ab96000183407a8003d393d5c39cf5040038073d61
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ace7aeba3d5c39ea0bbb570e7a82eab960026ec80000e7ac1e000139e8e0807a800070e000e000ea49cbb8000f26
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72d8000120cf5e8e73aeaed7a39cebaaae5807ac5e01ea01cdd3abda807374e000e01eb1580038e73aea
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013672939194) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x3b5e9ebd72ef5ed407af6ae3d5d572c0038000), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013672939194) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 7685355457
noncomputable def c152tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c00c30c30c0f030000c30030f00c3f030
noncomputable def c152tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc00f30c3cc0c330ff0c00330c0cc3c330
noncomputable def c152tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64560) c152tllll c152tlllr
noncomputable def c152tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fc30ff033fc3c3f0c0fc0c3f003fc3ccf0c33c0ccf0f03c000f0c03c0c0f0033c003f0
noncomputable def c152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c152tlll c152tllr
noncomputable def c152tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f3c33cf3cf0fc3c030f3cc3c0f0f3fc3c
noncomputable def c152tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0733013cc073c01f0ff3cffccc0043301
noncomputable def c152tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c152tlrll c152tlrlr
noncomputable def c152tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f07fcc100f073cc1f33043cc13f307f0c1cc304f0c1003073f013fc07ff01f03040cc1
noncomputable def c152tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c152tlrl c152tlrr
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c152tll c152tlr
noncomputable def c152trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff043fc1cff040fc1ccf04f3c1fcf07cfc1
noncomputable def c152trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33730cd3c3373f0dcc0373c0dccc3430cd
noncomputable def c152trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262081) c152trlll c152trllr
noncomputable def c152trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcbf3f20ffcbfcf2fc3c83cf20cfcbff3203cc8ff323cccb33cdcff340332fccc830f2
noncomputable def c152trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c152trll c152trlr
noncomputable def c152trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3bcf0e0fc3bf30e0cc38f30e03c38030e3f03bfc0ef3038f00efc0380c0e0f03bc30e
noncomputable def c152trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c3cf30ffcc3fc30ff303c030f0cc3fffcefcf38ffceff338f0cefc338fcce3cf3bc00f
noncomputable def c152trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c152trrl c152trrr
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x3f3c3f00), c152t⟩
theorem c152tllll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tllll.values = true := by
  decide +kernel
theorem c152tlllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlllr.values = true := by
  decide +kernel
theorem c152tlll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64560) c152tllll c152tlllr (by decide +kernel) c152tllll_closed c152tlllr_closed
theorem c152tllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tllr.values = true := by
  decide +kernel
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c152tlll c152tllr (by decide +kernel) c152tlll_closed c152tllr_closed
theorem c152tlrll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrll.values = true := by
  decide +kernel
theorem c152tlrlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrlr.values = true := by
  decide +kernel
theorem c152tlrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c152tlrll c152tlrlr (by decide +kernel) c152tlrll_closed c152tlrlr_closed
theorem c152tlrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrr.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c152tlrl c152tlrr (by decide +kernel) c152tlrl_closed c152tlrr_closed
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trlll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trlll.values = true := by
  decide +kernel
theorem c152trllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trllr.values = true := by
  decide +kernel
theorem c152trll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262081) c152trlll c152trllr (by decide +kernel) c152trlll_closed c152trllr_closed
theorem c152trlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trlr.values = true := by
  decide +kernel
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c152trll c152trlr (by decide +kernel) c152trll_closed c152trlr_closed
theorem c152trrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrl.values = true := by
  decide +kernel
theorem c152trrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrr.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c152trrl c152trrr (by decide +kernel) c152trrl_closed c152trrr_closed
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8965355457
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc000733ccfc303cc3f00f0c3c033000c3030ccc03f0
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d3c34fc10f073c1ff070c13304f013007c010307cc1
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf23ccbf32f3cbc320ccb0323f3403230cb332
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3c00ff33bfcec03f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 20485355457
noncomputable def c154tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30c0cc3c330c3cc30c30000c30030f00c3cc30
noncomputable def c154tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c00cf0c33c0f0f0c03c0c0f0f03c3f0f0
noncomputable def c154tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c154tllll c154tlllr
noncomputable def c154tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc3c3f003fc303f03f3c3fcf000fc0c3f0
noncomputable def c154tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f000fcf03f3c33cf3fc3c03cf30f3cf3c
noncomputable def c154tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c154tllrl c154tllrr
noncomputable def c154tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c154tlll c154tllr
noncomputable def c154tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33001ff3f3c3fcf3ff03cfcfc3f00cfcf33f0fcfc
noncomputable def c154tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3304f0c1fc307c0c1ccc073f010030730c1
noncomputable def c154tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c154tlrll c154tlrlr
noncomputable def c154tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf07c3c13f307fcc100f0433c1
noncomputable def c154tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c034300dcc034ffc1f3f043fc1cff07ffc1
noncomputable def c154tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c154tlrrl c154tlrrr
noncomputable def c154tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c154tlrl c154tlrr
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c154tll c154tlr
noncomputable def c154trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0dccc34f30dfcc37fc0d0f0373c0d3f034330d
noncomputable def c154trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf373ccd3fc37ff0dcc33433cd
noncomputable def c154trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c154trlll c154trllr
noncomputable def c154trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff320c3c80f3200cc8f332fccc8ff32
noncomputable def c154trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03bc00e3c0383ff2ff3c833f2fcfcbfff2
noncomputable def c154trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c154trlrl c154trlrr
noncomputable def c154trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c154trll c154trlr
noncomputable def c154trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3bf30e03c38330e3f03bfc0ef0c38f30e
noncomputable def c154trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3bfcce3cf3bf0ce3fc3bff0e3c338fcce
noncomputable def c154trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c154trrll c154trrlr
noncomputable def c154trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30fff03f030fc303ffff38003ff00fcf03f
noncomputable def c154trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfc0f3f3f0fffc3ff0cffcf3f
noncomputable def c154trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15423) c154trrrl c154trrrr
noncomputable def c154trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c154trrl c154trrr
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x3f3c3f00), c154t⟩
theorem c154tllll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllll.values = true := by
  decide +kernel
theorem c154tlllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlllr.values = true := by
  decide +kernel
theorem c154tlll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c154tllll c154tlllr (by decide +kernel) c154tllll_closed c154tlllr_closed
theorem c154tllrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllrl.values = true := by
  decide +kernel
theorem c154tllrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllrr.values = true := by
  decide +kernel
theorem c154tllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c154tllrl c154tllrr (by decide +kernel) c154tllrl_closed c154tllrr_closed
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c154tlll c154tllr (by decide +kernel) c154tlll_closed c154tllr_closed
theorem c154tlrll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrll.values = true := by
  decide +kernel
theorem c154tlrlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrlr.values = true := by
  decide +kernel
theorem c154tlrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c154tlrll c154tlrlr (by decide +kernel) c154tlrll_closed c154tlrlr_closed
theorem c154tlrrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrrl.values = true := by
  decide +kernel
theorem c154tlrrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrrr.values = true := by
  decide +kernel
theorem c154tlrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c154tlrrl c154tlrrr (by decide +kernel) c154tlrrl_closed c154tlrrr_closed
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c154tlrl c154tlrr (by decide +kernel) c154tlrl_closed c154tlrr_closed
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trlll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlll.values = true := by
  decide +kernel
theorem c154trllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trllr.values = true := by
  decide +kernel
theorem c154trll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c154trlll c154trllr (by decide +kernel) c154trlll_closed c154trllr_closed
theorem c154trlrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlrl.values = true := by
  decide +kernel
theorem c154trlrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlrr.values = true := by
  decide +kernel
theorem c154trlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c154trlrl c154trlrr (by decide +kernel) c154trlrl_closed c154trlrr_closed
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c154trll c154trlr (by decide +kernel) c154trll_closed c154trlr_closed
theorem c154trrll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrll.values = true := by
  decide +kernel
theorem c154trrlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrlr.values = true := by
  decide +kernel
theorem c154trrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c154trrll c154trrlr (by decide +kernel) c154trrll_closed c154trrlr_closed
theorem c154trrrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrrl.values = true := by
  decide +kernel
theorem c154trrrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrrr.values = true := by
  decide +kernel
theorem c154trrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15423) c154trrrl c154trrrr (by decide +kernel) c154trrrl_closed c154trrrr_closed
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c154trrl c154trrr (by decide +kernel) c154trrl_closed c154trrr_closed
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 21765355457
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cc3f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130343c1cf04fc1c304cc13004f010307cc1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff20038cf2f3c8ff2ccc8f323334fcd0ccbf32
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfffce00ff03f3c3bf0ef03830ecc3bcce
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 69395457
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3001ce7a007c00039e8aba001ce7a0f5700035cc000000006016d400001803d5c0000603b5700035cc
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01cf587b570e73d41ab9601cf56407a8003d390000000c806ae5800068d72da000fc84f570e73d41
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974342793720) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab9601facd8f570e7a82eed5c39ea0b80038003a9200000190e080004e7a38201ea0001c380000e7ac1e
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72da000100cf5e8e73aeaed7a39ceba8003807ac56af6b39ebae807a807374eaf6a01cdd380038e73aea
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32965635770) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15154529) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x3b5e9ebdaf6a03d7b571eae72db572c0038000), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974342793720) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32965635770) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15154529) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 133395457
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b519b960001a340798003b39000038c6d4400a00718d85b500000804f3700035c400000000600f37000018001e8000e3600000003201
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6769cb6800040372da00132880798071746000e01da9396dc8000992000e000e64800046363826e660000e08000006438201e60001c380000e36a1e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb6e5b9980f33cdce5b66e5e66799ce739c0038000), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 197395457
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72da000100c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e6a0e0000e096d4000038200000190e080038003992
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1130515923842) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72db372d6d4350741ce739c0038000), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1130515923842) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 261395457
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72da000100d08400004036a10000100d6d4000040301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b66e5ada86a1084200038000), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 453395457
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26e5801aad5000e01c71666e5800068d9b960022ad40798003c3901ec000e38000b00718e000000000600f3700001803cdc000d7100000003201
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cba8000d2372ea00035ac0038078b4e000e38c6789cb68000403000e000e6480000e38b1e00000190e08000463838201e60001c380798071746
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 5 3 5 0xf33cdd372c0038000), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 773395457
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xed5d0002739e8ab976000139e800018000739e83d5d0002739e801eae000035ccaf6ae000135cc000000000018001eae0000018072dbe00000990000f8000039e8
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xe73d613d5cb00273d59ed5cb00273d590000700073d6101eae04e73d41af6ae04e73d4100000000032013d5cb0000068d000f500003d39ed5cb000006cd
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2020528709698049) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xed5cb0027ab3601eae04e7a82eaf6ae04e7a82e3d5cb0027ab360000700003a920000000e7ac1e0000000064382000001ce7a382000f50000070eab96d00004f26
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xab96d000004830000700e73aea01ebd04e73aeaaf6bd04e73aea3d7b50027374eed7b50027374e3d7b59ce7aebaed7b59ce7aeba000f50007374e000070007ac56
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1054899416762) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3018627569761657) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x4e7300e730027300073000130000300000), (unpackWindows 12 4 5 0xaf6bd01ebded7b53d7b5000f5af6ae01eaeab96ded5cb3d5cb0000700000), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2020528709698049) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 3) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 3) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1054899416762) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 3) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3018627569761657) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 837395457
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72da000120c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e6a4e0000e096d4800038200000190e080038003992
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267954877314) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72db372d6d4b52749ce739c0038000), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267954877314) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 901395457
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72da000120d29480004836a52000120d6d4800048301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b66e5ada96a5294a40038000), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1029395457
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d6a0003696b5a8000da59b960001a36b5a8009aec0000000c805cba8000da572ea0026bb007b00038e0002c01c63826e58009ab400000000600f3700001803cdc000d71175a8009aec
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175d8000483ad76000120c0038e319e201e601c5d180038078b4e72da000120c079800070e000e000e6480000064382000e01c71640000e31c59000118e0e080000e38b1e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614923321) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 8 3 5 0xad6abad5cba80f33cdd372c0038000), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614923321) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 7685435457
noncomputable def c165tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0333c0c0f0ffcc300f0f03c3f33003cc3c030000c300303ccc0ff30
noncomputable def c165tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cf3cf3fc3c03cf0cf00ff0c3fc0c3f000fc303f0f0fc0cff0
noncomputable def c165tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c165tlll c165tllr
noncomputable def c165tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c307f0c100307c0c1cc307c3fcf3ff3c0fc3fcf3ff3cf33f33001
noncomputable def c165tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff07ffc1f3f043fc1cff04f3c1fcf0433c1cf307c3c1ccf040fc1
noncomputable def c165tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c165tlrl c165tlrr
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c165tll c165tlr
noncomputable def c165trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccbf332ccff73ffd00ccb3cfd3f3f730fdcccf73f3d0f3f7fcfd
noncomputable def c165trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0038f00efcfc83ff2fffc83cf2ff3c830f23fccbff32fc3c833f2
noncomputable def c165trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c165trll c165trlr
noncomputable def c165trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc338fcce3fc3bff0e3c3380f0ef3c38f30ef0c38330efcc383f0e
noncomputable def c165trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3fcfcff0f3c33cf3cf3fc0cff333cffce3cf3bf3cefff3803cf
noncomputable def c165trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c165trrl c165trrr
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x3f3c3f00), c165t⟩
theorem c165tlll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlll.values = true := by
  decide +kernel
theorem c165tllr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tllr.values = true := by
  decide +kernel
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c165tlll c165tllr (by decide +kernel) c165tlll_closed c165tllr_closed
theorem c165tlrl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlrl.values = true := by
  decide +kernel
theorem c165tlrr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlrr.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c165tlrl c165tlrr (by decide +kernel) c165tlrl_closed c165tlrr_closed
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trll.values = true := by
  decide +kernel
theorem c165trlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trlr.values = true := by
  decide +kernel
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c165trll c165trlr (by decide +kernel) c165trll_closed c165trlr_closed
theorem c165trrl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trrl.values = true := by
  decide +kernel
theorem c165trrr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trrr.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c165trrl c165trrr (by decide +kernel) c165trrl_closed c165trrr_closed
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 8965435457
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc300733ccfc303cc3f00f0c3c033000c3030ccc03f0
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf4fc10f073c1ff070c13307f01cc04f010307cc1
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf23ccbf32f3cbc320ccb0323ff403230cb332
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cff33bfcec33f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c167M : Machine 4 := unpackMachine4 20485435457
noncomputable def c167tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f0f0fc0c0f0000c30030f00c3c0f0
noncomputable def c167tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff3c03cf03f0fff003fc0cff0f3fc3fff0
noncomputable def c167tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c167tlll c167tllr
noncomputable def c167tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30400c1f0307fffcf3ff03ffc3fff33001
noncomputable def c167tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f4ffc1fff040fc10cf04f3c1fcf043fc1
noncomputable def c167tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c167tlrl c167tlrr
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c167tll c167tlr
noncomputable def c167trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332cfff4fffdffff7f3fd0cff733fd3cff43ffd
noncomputable def c167trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0383ff2f003bf0f2fccc80f320c3c833f2
noncomputable def c167trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c167trll c167trlr
noncomputable def c167trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c338ff0effc380f0e0cc38f30efcc383f0e
noncomputable def c167trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc0fff3ff3bc0fff0fffcfff
noncomputable def c167trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c167trrl c167trrr
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c167t⟩
theorem c167tlll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlll.values = true := by
  decide +kernel
theorem c167tllr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tllr.values = true := by
  decide +kernel
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c167tlll c167tllr (by decide +kernel) c167tlll_closed c167tllr_closed
theorem c167tlrl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlrl.values = true := by
  decide +kernel
theorem c167tlrr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlrr.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c167tlrl c167tlrr (by decide +kernel) c167tlrl_closed c167tlrr_closed
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trll.values = true := by
  decide +kernel
theorem c167trlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trlr.values = true := by
  decide +kernel
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c167trll c167trlr (by decide +kernel) c167trll_closed c167trlr_closed
theorem c167trrl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trrl.values = true := by
  decide +kernel
theorem c167trrr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trrr.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c167trrl c167trrr (by decide +kernel) c167trrl_closed c167trrr_closed
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 21765435457
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300703cc3f33fcc3c03f000c303003c33f0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7fc130f4cfd0f073c1c304cc1f304fc1
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bff2003b00e33cbcf2ccc8f32fcc8ff2
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffccecc38f0efc3bfce
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1413283497
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cf04fc1ff07cc103070c133043c1
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c8ff2ffcbf320ccb3323cc8cf2
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf300cc0f333fccecc38f0efc3bfce
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 2053283497
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf04fc1ff07cc103070c133043c1
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30effc8c0ef03bcf23ccbf3233c8ff2
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ffce3c3bf0ef338c33
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 2565283497
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0a273800038201e2000e8a4003806fa49000037be924009006f7d052580000804f1500034bc00000000600f15000018001e4000df400000003201
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe37be34a2a4800060f8a920012ec8078806f53e000e01d251949b8000892000e000e2480003df43824de20000e08000006438201e200014380000df491e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235049898882) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 10 3 5 0x149ba6f101e278aa2a4de2789ce739c0038000), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235049898882) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 3845283497
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038261ce0000e080788003a29000e01be9240000defa4901e4000df40009006f7d000000000600f1500001803c54000d2f00000003201
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a92000183c078806f53e000e01d25180038def8d201e20001438003800389252580000e0800000643820000f7d0e080000df491e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289429713794) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 9 3 5 0xf1525878aa2a4a58761ce739c0038000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289429713794) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 5253283497
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c1c3f33fc00043f0cfc00f000c3030c3c303c
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8fc1ff043c13307cc1cf04032
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc3bff2f03bcf2fcc8cf23fc830e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfc03cc0fc00cc03003c0cf
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 5573283497
noncomputable def c174tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x160034d3600005834d34d80754c00074b4c1d531d4d32d30754c01d4cb4c0075800034d80754c0034cb4c1d53034d32d31b54c00001d200000000000c00754c000003001d53000032d30754c4d34cb4c
noncomputable def c174tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc2ce000220392ce38000880e556d500075831000000003100401d50000d83154c2c000880e4755601d4d36055b58001d4d8000167534d3600005934d34d8001d64d34d36000759d4d34d81531000021380
noncomputable def c174tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2018856194912) c174tlll c174tllr
noncomputable def c174tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3107020000134d81c0957c7000007021c71c00001c09f1c7000007028d57c00001c0800074d34d85900755d4d3616400000d34d8591d5300213610400070034d8590000134d36164755b01d4d859
noncomputable def c174tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x38e3802208ce956d500020c4e54c2c02208ce8c2ce0088233a2ce3802208ce8e8d500001f221d530022040b800004d36161e0001c0003544800000d36161e2e35400007c8801d521361b32
noncomputable def c174tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339664910) c174tlrl c174tlrr
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199025000505) c174tll c174tlr
noncomputable def c174trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d57536166e30b8c0008560800074d34d5621d56c0213558800070d34d5620001dd4d355880007003616560001d34d8595801d57534cc4e0075434d3313801d54d34cc4e0075407533138755b01d61656
noncomputable def c174trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xe38e0000ce4f54c2c00d3393cc2ce0000ce4f38e380000383d530b0000ce4f2ce380003393d530b00000e0f30b380000383cb38e0000080338e8c00085608c2ce0000080338e380000200cb38e00000e0f
noncomputable def c174trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 197512661177730) c174trll c174trlr
noncomputable def c174trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc2ce7534ce4f2ce39d4d3393ce38e4d34ce4f30b3934d3393cb38e4d34ce4f54c2dd4d3393cb38e0d34ce4f38e3834d3393d530b0d34ce4f2ce3800d3393ce38e0034ce4f30b3834d3393d530b4d34ce4f
noncomputable def c174trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2ce38000039dce38e00000e7738e38001d393d530b00000e7730b38000039dd530b00074e4f30b38001d393cb38e01d4ce4f54c2c0753393cc2ce01d4ce4f38e380753393cb38e00074e4f
noncomputable def c174trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250200991256143) c174trrl c174trrr
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 214190022512207) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014343121998) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x7407537534d34d30d34c02130034c00080000c0000), (unpackWindows 19 3 6 0xe3a32ce8cc2e38d57c755b3a354b8d555b5401d538e38b38e30b38754c54c2d57c77c71c71c70001c0000), c174t⟩
theorem c174tlll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlll.values = true := by
  decide +kernel
theorem c174tllr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tllr.values = true := by
  decide +kernel
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2018856194912) c174tlll c174tllr (by decide +kernel) c174tlll_closed c174tllr_closed
theorem c174tlrl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlrl.values = true := by
  decide +kernel
theorem c174tlrr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlrr.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339664910) c174tlrl c174tlrr (by decide +kernel) c174tlrl_closed c174tlrr_closed
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199025000505) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trll.values = true := by
  decide +kernel
theorem c174trlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trlr.values = true := by
  decide +kernel
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 197512661177730) c174trll c174trlr (by decide +kernel) c174trll_closed c174trlr_closed
theorem c174trrl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trrl.values = true := by
  decide +kernel
theorem c174trrr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trrr.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250200991256143) c174trrl c174trrr (by decide +kernel) c174trrl_closed c174trrr_closed
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 214190022512207) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014343121998) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 5893283497
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c1c3f33fc30043f0cfc00f000c3030c3c303c
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc38c0ef03800e3fcbff2c03830e
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfc03cc0fc0ccc33003c0cf
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 7813283497
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b510000000c8040798003b29000038c6d4407a00038d8002801c6360f35000c7a400000000600f3500001803cd4000d3114fd0000201
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a4800060f9a9e00034cc0038e319da01e601c55180038076a4e9a9e00133a94fc8000992000e000e64800046363827e660000e08000006438201e600014380000e36a1e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x14fcbf3301e7353cf35666799ce739c0038000), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 7941283497
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e080004e7838201ea000f0c40038073c59000039cf16407b00039e0002c01ce780f56000e8ac00000000600f5600001803d58000d7300000003201
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac5800070fab2200034ef48400004038e90000100d91d0000403000e01e2d580038e73ae2000e000ea480000e78b1e01ea01cd9390840000403
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883344910) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 9 3 5 0x323a01eb5644f564748d21084200038000), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883344910) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8453283497
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x760000355a17312000555687573000002d5075cc0000cb547573000032d5075cc0003912c75730000e44b0c2de000015100000000000c0075cc00000300311780000544075cc00000b54
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xc41c080000555687020000035556985730b00055a795cc44001569e475cc01555a49757300555692400000000c40130b2400001004c461000004010075c000368c4000700355a61
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 103082710376) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5dd5c0015315801d700354c561d730055a4919d5cc015692460075c00153159d5cc0156922e0075d555a74c9730b00011e260001c00035c4800000d56981e1d730055a48b9775755569d32
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1730b00000e0f5cc44000084edd5dd0d55576a5cc4400047a19730b000009037577405555da800070d55576a0001c00da617800070155576a1d77405555da875dd0d55576a
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412690526063702) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2022929599502) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xd55405550035400150000c0000), (unpackWindows 10 3 6 0x7577475dd5dd5c01d75cc45d5cc1d731730b0001c0000), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 103082710376) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412690526063702) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2022929599502) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 8965291497
noncomputable def c179tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6b316bfa2b43ee97bfa2b486a00035e8800381994a7072a00035e883ee96bfa2b498a800026280e5000332406a680000600000000006001a20000060074a800026283ee80034264
noncomputable def c179tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x99001af8af00039fad9f187501fad8af09901fad8af075001af8af03f281af7ec80e996bf5ad83f29fad7ec86b30003a6bc6ac1fad7ec86ac01af7ec80e997bf5ad8
noncomputable def c179tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7366267347636) c179tlll c179tllr
noncomputable def c179tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x1dfad8c996ae5fad64a186d40034469001c199385172d400344693ee800a54850e3400320210000ca52c3986a17bf5b5086a16bf5b5072a17bf5b500000003080100016cf2c39
noncomputable def c179tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x3ee97c591016b317c5910186d57bfa8c13ee96c591016b316c5910172d56bfa8c186d56bfa8c13ee801390a96ae41af64a13f0c1af64a16b3001390a972d57bfa8c1
noncomputable def c179tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4333079717025) c179tlrl c179tlrr
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7877351660368) c179tll c179tlr
noncomputable def c179trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0xc9c1c1e00016c61c1e0e34000100e00012960e0200027960e02001c0031a126b317bc81456b3000a554d6b316bc81450e7d7bf6d293ee96bc81453ee97bc814500001840e02
noncomputable def c179trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x72d56b260e686d56b260e63f0c1a250d66ae5fd450d63f0dfd450d6001dfb64c7e0e7c1997496001cca53e5a72d4000344e86d4000344e001d6cf3e5a6ae41a250d6
noncomputable def c179trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7542417462) c179trll c179trlr
noncomputable def c179trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6ae56c56b223f0d6c56b226ae40136b2272d41af991686d41af99163f0c0136b220e7d7b2950e72d5fad99160e7e2c886ea86d57b260e60e7c9c886ea0e7d6b2950e86d5fad9916
noncomputable def c179trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x75441af78ff99441af78ff994c000140f7545fad78ff9945fad78ff86d62c873320e7dfad753e86d49c873323f0d7c56b2272d49c8733272d62c873327484000140f
noncomputable def c179trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7345866631970) c179trrl c179trrr
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7891326230758) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995740314921) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x5b3d7c55b157bf5afc1af7eb4ca50664013000c000), (unpackWindows 10 2 7 0x6b30fc33ee9ab986d5cb50e7c38d001c000), c179t⟩
theorem c179tlll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlll.values = true := by
  decide +kernel
theorem c179tllr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tllr.values = true := by
  decide +kernel
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7366267347636) c179tlll c179tllr (by decide +kernel) c179tlll_closed c179tllr_closed
theorem c179tlrl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlrl.values = true := by
  decide +kernel
theorem c179tlrr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlrr.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4333079717025) c179tlrl c179tlrr (by decide +kernel) c179tlrl_closed c179tlrr_closed
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7877351660368) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trll.values = true := by
  decide +kernel
theorem c179trlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trlr.values = true := by
  decide +kernel
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7542417462) c179trll c179trlr (by decide +kernel) c179trll_closed c179trlr_closed
theorem c179trrl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trrl.values = true := by
  decide +kernel
theorem c179trrr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trrr.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7345866631970) c179trrl c179trrr (by decide +kernel) c179trrl_closed c179trrr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7891326230758) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995740314921) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 8965299497
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071c5901e6000f0a66a70000d31000038c716400b00718e00000000c804f3500034c400000000600f35000018001ec000e380f35000c725
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aaa00027aa6a4800060f01e601c55180038078b4e000e38c67880038003992000038e2c78000463838255660000e08000006438201e60001438f35001aaba
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2968761926530) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0x4d55556603ccf35566799ce739c0038000), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2968761926530) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 8965307497
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0b273800038201e6000eca40038071b51000038c6d4400a00718d80000000c804f3500034c400000000600f35000018001e8000e360f35000c725
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da9a92000183e6a70000cb201e601c55180038076a4e01e60001438003800399253b20000e080000064382000118d8e080000e36a1e
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2032459056002) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0x29d901e73538f353b27c9ce739c0038000), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2032459056002) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 8965347497
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a738000382af4e0000e080000e31c5901e6000f0a40038071c5939ce0000e0800b00718e00000000c804f3500034c400000000600f35000018001ec000e380f35000c725
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c678a6a4800060f3cf60032ae80798071546000e01e2d380000e38b1e01e6063b6a8079800050e00000190e080004638382000e000e64a7ba8000eb2
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804938371970) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e200300018000), (unpackWindows 10 3 5 0x375e9e7b9eea03ccf3557a7e9ce739c0038000), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804938371970) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8965379497
noncomputable def c183tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xe996d15ae062c8003aab88ac8003aab852eaad1a6b452e96d1a6b43ef16d1a6b43ef2ad1a6b43ef00034264752800036487928000364852880000600000000006001a2000006000e50003324000381994a70
noncomputable def c183tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x3ef00036f54003a8ada32052e80036f5475281d59f18752a8ad9f18792a8ad9f1879281d59f183f301d5a3003f328ada300535a8ada30062caad15ae08ac96d15ae00e9aad15ae08acaad15ae053581d5a300
noncomputable def c183tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6788578630368) c183tlll c183tllr
noncomputable def c183tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x52e800a56dd52c41d580c93f141d580c952c68ad80c98aa40035c89001e8ad90993f168ad80c93ef000a568500016d12c39001c199385178ac00024290e34003202174ac00024290000ca52c3962a40035c89
noncomputable def c183tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x52e96be874d3ef16be874d0e7d6d1713152eaacf69293ef2acf69290e7ead1713152e96cf692952e801b69293ef001b6929750c1d58cf9750e8ad8cf9790e8ad8cf9790c1d58cf93ef16cf6929
noncomputable def c183tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4325032744669) c183tlrl c183tlrr
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 198657) c183tll c183tlr
noncomputable def c183trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x1d6d13e5a001c1902836001cca53e5a0000c9c1c1e0e34000100e001c0031a1200016c81c1e00012960e028aa6ad1715900001840e028aa56d171593ef2abe874d62a56d1715962a6ad1715900028960e02
noncomputable def c183trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x62a6ac0acc68aa6ac0acc662a56c0acc652e801294ae3ef001294ae8aa56c0acc652c68b864a652c41ae64a63f141ae64a6001e8b84c7e62a4000446e8aa4000446e0e7c19978963f168b864a6
noncomputable def c183trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8234548826) c183trll c183trlr
noncomputable def c183trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x3ef2ac6950e3ef16c6950e52eaac6950e0e7e7b48af28aa67b462ea0e7cdb48af252e96c6950e8aa4db462ea3f16acf52d262a4db462ea3f156cf52d23f1401b52d252c56cf52d252c6acf52d262a67b462ea
noncomputable def c183trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x754c1d57d47794c1d57d47754e8ad7d4774dc000140f78dc000140f794e8ad7d470e7c1d579468aa41d5753e0e7e8ad79468aa68ad753e0e7eac0991662a68ad753e62a41d5753e7884000140f
noncomputable def c183trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995740391702) c183trrl c183trrr
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5687612232402) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5697991247693) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x1d5ab456d1ab3d6cfa2b4ca5006c199000c000), (unpackWindows 10 2 7 0x3f14fbc52e94b18aa58a90e7c38d001c000), c183t⟩
theorem c183tlll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlll.values = true := by
  decide +kernel
theorem c183tllr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tllr.values = true := by
  decide +kernel
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6788578630368) c183tlll c183tllr (by decide +kernel) c183tlll_closed c183tllr_closed
theorem c183tlrl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlrl.values = true := by
  decide +kernel
theorem c183tlrr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlrr.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4325032744669) c183tlrl c183tlrr (by decide +kernel) c183tlrl_closed c183tlrr_closed
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 198657) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trll.values = true := by
  decide +kernel
theorem c183trlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trlr.values = true := by
  decide +kernel
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8234548826) c183trll c183trlr (by decide +kernel) c183trll_closed c183trlr_closed
theorem c183trrl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trrl.values = true := by
  decide +kernel
theorem c183trrr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trrr.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995740391702) c183trrl c183trrr (by decide +kernel) c183trrl_closed c183trrr_closed
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5687612232402) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5697991247693) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 8965387497
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0b273800038201e6000eca40038071b51000038c6d4400a00718d80000000c804f3500034c400000000600f35000018001e8000e360f35000c7a5
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da9a92000183e6a78000cb201e601c55180038076a4e01e60001438003800399253f20000e080000064382000118d8e080000e36a1e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2169898009474) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0x29f901e7353cf353f27c9ce739c0038000), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2169898009474) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 8965419497
noncomputable def c185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b528f8e0002c01c638007b00038e001ec063e38007b328f8e03cd4063d310f35328f4c400000000600f3500001803cd4000d310f35528f4c4
noncomputable def c185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79d28fc29000e01c71640798003c2901e6063f0a4079b28fc293cd40651e94f3532947a5002d47c638000000032013cd40031e94f3552947a5
noncomputable def c185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005159648) c185tll c185tlr
noncomputable def c185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79807154601e6c7c55180038003992000038e2c780003e38b1e00000190e080004638382000f47c71640000e31c590000f8c7164079800050e
noncomputable def c185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a934a528fe6a4800ca3f9a9206528fe6a4b294a3f000e38c6788003be319e2000e01e2d38003b1f8b4e000f47e2d3a6a4800060f
noncomputable def c185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32700831046) c185trl c185trr
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 991894617) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x294a32940328f8c4718d1f163e201c6947b28f031e00300018000), (unpackWindows 4 3 5 0x1e679a80038000), c185t⟩
theorem c185tll_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tll.values = true := by
  decide +kernel
theorem c185tlr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tlr.values = true := by
  decide +kernel
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005159648) c185tll c185tlr (by decide +kernel) c185tll_closed c185tlr_closed
theorem c185trl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trl.values = true := by
  decide +kernel
theorem c185trr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trr.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32700831046) c185trl c185trr (by decide +kernel) c185trl_closed c185trr_closed
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 2) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 991894617) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 8965427497
noncomputable def c186tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ba03b1eb09ee838c7ac27ba4631eb09ee9d8c7ac27ba0003eb000000000600f3500001809ee80003ac27ba0071eb0
noncomputable def c186tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ba0fbdeb09ee918f7ac27ba763deb09ee80ef7ac27ba007deb09ee91ec7ac27ba77b1eb09ee80077ac27ba0e3deb0
noncomputable def c186tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730005044912) c186tllll c186tlllr
noncomputable def c186tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3547b14c43cd5d8c5310f3503b14c43cd43ec5310f350e314c49ee9def7ac0f3500034c43cd401c5310f3546314c4
noncomputable def c186tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3577bd4c43cd40ef5310f350fbd4c43cd51ef5310f35463d4c43cd40075310f35007d4c43cd438f5310f35763d4c4
noncomputable def c186tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045144736964) c186tllrl c186tllrr
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730063814320) c186tlll c186tllr
noncomputable def c186tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3b001d8e001ec3ec638007b47b18e001eddec638000b76318e0002c01c638000b0e318e0002d18c638007b03b18e0
noncomputable def c186tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf35000c7a53ced1ef6380f3b77bd8e00000000c804f3b03bd8e03cec38f6380f3b463d8e03cedd8f6380f3b0fbd8e0
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046630357216) c186tlrll c186tlrlr
noncomputable def c186tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3d801dc513cd51eb1e94f3577ac7a501e6000f0a4f3503ac7a53cd438b1e94f35462c7a53cd5d8b1e94f350fac7a5
noncomputable def c186tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe31c593cf71ef7144f3df7bdc51000e01c7164f3d83bdc513cf638f7144f3dc63dc513cf7d8f7144f3d8fbdc51
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047301446737) c186tlrrl c186tlrrr
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019674533) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33017575648) c186tll c186tlr
noncomputable def c186trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800399200000190e08000463838201e60001438079c7b1c59000fd8c716407983b1c5901e63ec7164079f7b1c59
noncomputable def c186trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3dc62ca3e3cf600328f8f3d806ca3e3cf638b28f8079c58fdaa000118e2c78079818fdaa01e6363f6a8079f58fdaa
noncomputable def c186trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14912286) c186trlll c186trllr
noncomputable def c186trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7983b154601e638c5518079c63154601e7d8c5518f3df7aca3e3cf60eb28f8f3d8faca3e3cf71eb28f80798071546
noncomputable def c186trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x798fb8b6e000f18c6788003f6319e201e60ee2db8003f638b4e01e71ec5518079f7b1546000e01e2d380038e319e2
noncomputable def c186trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32631362886) c186trlrl c186trlrr
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047424846398) c186trll c186trlr
noncomputable def c186trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a48fb16479a9318c591e6a4f6316479a920ec591e6a4807164701e7dee2dba6a4800060f9a92000d91e6a48e31647
noncomputable def c186trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4c7bd6479a93d8f591e6a483bd6479a923ef591e6a48e3d6479a93dec591e6a4801d6479a9201f591e6a4c63d647
noncomputable def c186trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655572923975) c186trrll c186trrlr
noncomputable def c186trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4c7b16779a93d8c59de6a483b16779a923ec59de6a48e316779a9200019de6a480036779a9201c59de6a4c631677
noncomputable def c186trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4f7bd6779a920ef59de6a48fbd6779a931ef59de6a4c63d6779a9200759de6a4807d6779a9238f59de6a4f63d677
noncomputable def c186trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655623255671) c186trrrl c186trrrr
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655623304775) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32690113390) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73604185) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 5 0xef7b1ef47de83bdec7b18f471e807d003bdec63d88fb10763d8c63188e3100e3deb23d60fac0759d8b23160e2c00d800300018000), (unpackWindows 5 3 5 0x1e7b01e679a80038000), c186t⟩
theorem c186tllll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllll.values = true := by
  decide +kernel
theorem c186tlllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlllr.values = true := by
  decide +kernel
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730005044912) c186tllll c186tlllr (by decide +kernel) c186tllll_closed c186tlllr_closed
theorem c186tllrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllrl.values = true := by
  decide +kernel
theorem c186tllrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllrr.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045144736964) c186tllrl c186tllrr (by decide +kernel) c186tllrl_closed c186tllrr_closed
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730063814320) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrll.values = true := by
  decide +kernel
theorem c186tlrlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrlr.values = true := by
  decide +kernel
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046630357216) c186tlrll c186tlrlr (by decide +kernel) c186tlrll_closed c186tlrlr_closed
theorem c186tlrrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrrl.values = true := by
  decide +kernel
theorem c186tlrrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrrr.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047301446737) c186tlrrl c186tlrrr (by decide +kernel) c186tlrrl_closed c186tlrrr_closed
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019674533) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33017575648) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trlll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlll.values = true := by
  decide +kernel
theorem c186trllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trllr.values = true := by
  decide +kernel
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14912286) c186trlll c186trllr (by decide +kernel) c186trlll_closed c186trllr_closed
theorem c186trlrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlrl.values = true := by
  decide +kernel
theorem c186trlrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlrr.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32631362886) c186trlrl c186trlrr (by decide +kernel) c186trlrl_closed c186trlrr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047424846398) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrll.values = true := by
  decide +kernel
theorem c186trrlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrlr.values = true := by
  decide +kernel
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655572923975) c186trrll c186trrlr (by decide +kernel) c186trrll_closed c186trrlr_closed
theorem c186trrrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrrl.values = true := by
  decide +kernel
theorem c186trrrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrrr.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655623255671) c186trrrl c186trrrr (by decide +kernel) c186trrrl_closed c186trrrr_closed
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655623304775) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32690113390) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73604185) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c187M : Machine 4 := unpackMachine4 10245283497
noncomputable def c187tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x3ee97cd9eb46b297cd9eb43ee96cd9eb472a00035e8882a00035e886b296cd9eb43ee8003426494a800026280e5000332406a680000600000000006001a20000060074a8000262800381994a70
noncomputable def c187tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x3a6ad9b1072a16cd5b4874f81af86f074fa6ad86f094fa6ad86f094f81af86f03f201af9ac80e996cd5ad83f226ad9ac86b28003a2bc6ac26ad9ac86ac01af9ac80e997cd5ad8
noncomputable def c187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4322884821692) c187tlll c187tllr
noncomputable def c187tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x3f066ad64a16ae41af64a1001e6ad889972d4003446982d400344696ae66ad64a10000ca52c3900016cd2c390000003080172a17cd5b4882a17cd5b480e340032021001c1993851
noncomputable def c187tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0xe7d7cd6d2100001840e026b297c38cf96b296c38cf93ee97c38cf90e7d6cd6d2172d57cda4c182d57cda4c172d56cda4c13ee80138ca96b280138ca982d56cda4c13ee96c38cf9
noncomputable def c187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4330429047969) c187tlrl c187tlrr
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8976864205640) c187tll c187tlr
noncomputable def c187trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x1e6b64c7e3ee800a5486001d6cd3e5a82d4000344e001cca53e5a001d7cd3e5a00016c41c1e001c1902836001c0031a1200026960e020e34000100e0000c9c1c1e72d4000344e
noncomputable def c187trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0xe7d7b2910672d66ad950e0e7e1c682ea82d57b260e60e7c9c682ea0e7d6b2910672d56b260e682d56b260e66ae66d250d66ae41a250d63f041a250d63f066d250d672d57b260e6
noncomputable def c187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995385504918) c187trll c187trlr
noncomputable def c187trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x82d61c6732a0e7e6ad753682d49c6732a3f057c36b1a72d49c6732a72d61c6732a6ae56c36b1a3f056c36b1a6ae40136b1a72d41af950e82d41af950e3f040136b1a6ae57c36b1a
noncomputable def c187trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x753c1af7937953c1af7937753e6ad79377544000140f9544000140f953e6ad79373ee800a55466b2800a55463ee97bc7d3e3ee96bc7d3e6b296bc7d3e6b297bc7d3e7484000140f
noncomputable def c187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995386946870) c187trrl c187trrr
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8991089202446) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 311823874) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x17cd5b357c35b0c1af9ab4ca50664013000c000), (unpackWindows 10 2 7 0x6b28fc13ee9ab982d5cb50e7c38d001c000), c187t⟩
theorem c187tlll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlll.values = true := by
  decide +kernel
theorem c187tllr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tllr.values = true := by
  decide +kernel
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4322884821692) c187tlll c187tllr (by decide +kernel) c187tlll_closed c187tllr_closed
theorem c187tlrl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlrl.values = true := by
  decide +kernel
theorem c187tlrr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlrr.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4330429047969) c187tlrl c187tlrr (by decide +kernel) c187tlrl_closed c187tlrr_closed
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8976864205640) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trll.values = true := by
  decide +kernel
theorem c187trlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trlr.values = true := by
  decide +kernel
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995385504918) c187trll c187trlr (by decide +kernel) c187trll_closed c187trlr_closed
theorem c187trrl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trrl.values = true := by
  decide +kernel
theorem c187trrr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trrr.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995386946870) c187trrl c187trrr (by decide +kernel) c187trrl_closed c187trrr_closed
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8991089202446) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 311823874) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 11653283497
noncomputable def c188tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc0c3f0f0fc00ff0f03c003f0000c3c030303c303f0
noncomputable def c188tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0130007c001f0c07c3fcf3fc3c03cf03f3cffc
noncomputable def c188tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c188tlll c188tllr
noncomputable def c188tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc1fcf040fc1f3f0733c13c307f0c10cf04f3c1
noncomputable def c188tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332fc0c8fc32ff0cb30323ff07ffc10c0c8f032
noncomputable def c188tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c188tlrl c188tlrr
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c188tll c188tlr
noncomputable def c188trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20cfcbf3f20ffc830f203cc8ff32ffccbf0f2
noncomputable def c188trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0e03c3bcf0e0fc38f30efc038330eccc3bf30e
noncomputable def c188trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c188trll c188trlr
noncomputable def c188trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0033ff3bffcecc00cf3ceffc38f0cefc33bf3ce
noncomputable def c188trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcff3c3f30cfccf3f300f3f00ffc03f003fc30f
noncomputable def c188trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c188trrl c188trrr
noncomputable def c188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c188trl c188trr
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c188t⟩
theorem c188tlll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlll.values = true := by
  decide +kernel
theorem c188tllr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tllr.values = true := by
  decide +kernel
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c188tlll c188tllr (by decide +kernel) c188tlll_closed c188tllr_closed
theorem c188tlrl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlrl.values = true := by
  decide +kernel
theorem c188tlrr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlrr.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c188tlrl c188tlrr (by decide +kernel) c188tlrl_closed c188tlrr_closed
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188trll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trll.values = true := by
  decide +kernel
theorem c188trlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trlr.values = true := by
  decide +kernel
theorem c188trl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c188trll c188trlr (by decide +kernel) c188trll_closed c188trlr_closed
theorem c188trrl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trrl.values = true := by
  decide +kernel
theorem c188trrr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trrr.values = true := by
  decide +kernel
theorem c188trr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c188trrl c188trrr (by decide +kernel) c188trrl_closed c188trrr_closed
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c188trl c188trr (by decide +kernel) c188trl_closed c188trr_closed
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 11909283497
noncomputable def c189tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0c0f0f03c3c330000c3c030f30c3cf30
noncomputable def c189tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3cff0f00f00ff000fc0c3f0f0fc0cff0
noncomputable def c189tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c189tlll c189tllr
noncomputable def c189tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307cffc00307ccfcf0cf3cf3cf03f3c3fc
noncomputable def c189tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8033203cc83fc10cf04f3c103f04ffc1
noncomputable def c189tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c189tlrl c189tlrr
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248892) c189tll c189tlr
noncomputable def c189trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38f30e03c38fc0e0cfc83ff23c038330e
noncomputable def c189trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00cf003cf00cffce3c338fcce3cf3b3003
noncomputable def c189trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c189trll c189trlr
noncomputable def c189trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf303fc00fcc03f33c3cfc0f30c3cf30f3fc3
noncomputable def c189trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0ff0c3f330ff3c3f30cf
noncomputable def c189trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c189trrl c189trrr
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c189t⟩
theorem c189tlll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlll.values = true := by
  decide +kernel
theorem c189tllr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tllr.values = true := by
  decide +kernel
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c189tlll c189tllr (by decide +kernel) c189tlll_closed c189tllr_closed
theorem c189tlrl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlrl.values = true := by
  decide +kernel
theorem c189tlrr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlrr.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c189tlrl c189tlrr (by decide +kernel) c189tlrl_closed c189tlrr_closed
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248892) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trll.values = true := by
  decide +kernel
theorem c189trlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trlr.values = true := by
  decide +kernel
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c189trll c189trlr (by decide +kernel) c189trll_closed c189trlr_closed
theorem c189trrl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trrl.values = true := by
  decide +kernel
theorem c189trrr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trrr.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c189trrl c189trrr (by decide +kernel) c189trrl_closed c189trrr_closed
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 12293283497
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1e7a0018c8f000014632318d801e7a0000c8f0000f4631918d8000f4001918d8000f4031918d800014032318d8000f4000038d801e6a031914c401e6a631914c401e6a000034c4000000000018001e6a0000018001e6a001914c400014000718d8
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xf300191b69000f303191b690000763231b510000000e31b510000703231b510000064631b5101e796318ce3901e790018ce3901e790318ce39000f300003b2901e7a6318c8f0000000000320101e790000ce390000700071b51
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33509386799344) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x7646319da0000763236a4e0000700e319da0000700076a4e000f303231546000f3632315460000703236a4e0000064636a1e00007000039920000000e36a1e000008c6363820000000064382000001c636382000f30000050e000f300071546
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3cd490318c6473cd496318c6473cd490000c647000f30318ecab000f36318ecab3cd490018c64701e6a6318c72701e6a0018c72701e6a0318c7273cd490000060f000f30319cd66000f36319cd6601e6a0000c727000f30018ecab
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1043678743910) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1045339642729) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x64631632310323100e31631910319100191000716318c0318c0018c0000c0000300000), (unpackWindows 4 4 5 0xf301e6a0000700000), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33509386799344) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 3) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 3) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1043678743910) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 3) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1045339642729) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 12549283497
noncomputable def c191tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0003c0c0f0f03c3c330000c3c030f30c3cf30
noncomputable def c191tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33cf3fc3c03cf30f00ff000fc0c3f0f0fc0cff0
noncomputable def c191tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c191tlll c191tllr
noncomputable def c191tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c100304f0c13f307c3fcf03f030fcf33f3cffc
noncomputable def c191tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f203cc830f20f3c8ffc13cf040fc10ff040332
noncomputable def c191tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c191tlrl c191tlrr
noncomputable def c191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c191tll c191tlr
noncomputable def c191trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcce0fc38ff0e3c338f30e3c038fc0e0cc380f0e
noncomputable def c191trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f33f0cf3333cfcccf0333ff380033cc0cf3c33
noncomputable def c191trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c191trll c191trlr
noncomputable def c191trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0fcc03cf00ff303fc00fccfcf3ff30003c300f
noncomputable def c191trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0ff0c3f330ff3c3f30cf
noncomputable def c191trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64527) c191trrl c191trrr
noncomputable def c191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c191trl c191trr
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c191t⟩
theorem c191tlll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlll.values = true := by
  decide +kernel
theorem c191tllr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tllr.values = true := by
  decide +kernel
theorem c191tll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c191tlll c191tllr (by decide +kernel) c191tlll_closed c191tllr_closed
theorem c191tlrl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlrl.values = true := by
  decide +kernel
theorem c191tlrr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlrr.values = true := by
  decide +kernel
theorem c191tlr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c191tlrl c191tlrr (by decide +kernel) c191tlrl_closed c191tlrr_closed
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c191tll c191tlr (by decide +kernel) c191tll_closed c191tlr_closed
theorem c191trll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trll.values = true := by
  decide +kernel
theorem c191trlr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trlr.values = true := by
  decide +kernel
theorem c191trl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c191trll c191trlr (by decide +kernel) c191trll_closed c191trlr_closed
theorem c191trrl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trrl.values = true := by
  decide +kernel
theorem c191trrr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trrr.values = true := by
  decide +kernel
theorem c191trr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64527) c191trrl c191trrr (by decide +kernel) c191trrl_closed c191trrr_closed
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c191trl c191trr (by decide +kernel) c191trl_closed c191trr_closed
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 14085299497
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38c7164e7380003829b12000f4f589d000050d01e6000f0c40038071c594e94000080407b00038e0002c01c6381897800018000000000600f3600001803cd8000d3100000003201
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e319e29b120001e3c0798071646000038e2c7989d0004aaa000e01e2d38079800060e4eaa00026480000064382acce0000e0b5598000382000118e0e080038003992
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xc4e93aaeab301e679b26c4d66799ce739c0038000), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 14085315497
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4dac000ecd6d6b0003b358a92000ecd4000000320101e2000e8a549b0003b3501e4000df42d6680001803c54000d2f1496800018000000000600f1500001804d9a0000600009006f7d0
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x136b000068fb5ac0001a3e2a4800068f000e01d25180038def8d2526c0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xb5ac9b5949b00f13c5515240038000), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 14085379497
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3d590002739e8ed590002739e8000f8000039e8ab136000139e800018000739e8627f60000099001eac000034cc000000000018001eac00000180ab12f00000180af6ac000134cc
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xed58900273d590000700073d61af6ac04e73d41ab13f00013d593d58900273d593d58900003fbded58900003fbd0000000003201ab13f0000058d000f500003d3101eac04e73d41
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1732740131062273) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3d7b59ce7aeb2ed7b59ce7aeb2af6ac04e7a826ab13f00004b2e000f59ce7aeb20000700003a920000000e7ac1e0000000064382000001ce7a382000f50000060e01eac04e7a826
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xed589000007cf3d5890027ab7eed5890027ab7e3d5890000078f0000700e73aea01ebd04e73aea3d7b50027364eed7b50027364e000070007ac56af6bd04e73aea
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052267460174) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 15154529) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x4e7300e730027300073000130000300000), (unpackWindows 12 4 5 0xab13faf6bd01ebded7b53d7b5000f5af6ac01eaced5893d5890000700000), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1732740131062273) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 3) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 3) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052267460174) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 3) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 15154529) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 14085387497
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a700718e0dcd4000d31149a00038e001ec000e381496800018000000000600f3500001804f540000600f3500034c4
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01c71677350e31c399a9201c71466a48003eb50000000c8040798003c29527a000f0a4f350e31c39
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953255136) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79c638daa000038e2c78f350e38726dcd438e1c9949e800050e00000190e08000463838201e600014380038003992
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a920001a3f73d8e319e29a9201e29d80038e319e201e601c551a7b98071546000e01e2d38f3d8e319e2
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729928002986) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x149eee7b3cf73dcc079ee6a3cd535240038000), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953255136) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729928002986) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 14085395497
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4dee000eed6f7b8003bb58a92000eed4000000320101e2000e8a549b8003bb501e4000df42f7680001803c54000d2f1496800018000000000600f1500001804dda0000600009006f7d0
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x137b800068fbdee0001a3e2a4800068f000e01d25180038def8d2526e0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xbdee9bdd49b80f13c5515240038000), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 14085419497
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x149b8fafaf4526e000ebd2f5b8003af4003001c63a007c0faf8e801f0febe3a000c75f18e83cd4febd310f3500034c43cd43ebd311496800018000000000600f350000180bd5a000060007c00038e8
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f5bf5fd7d5bd6e01f5f5549bf5fd7d5adea000fad66a48003eb54dea000fad549b807d7d501e63ebf4a4f3575fd7a501e6000f4a40000003201526efebebd2f5bbfafaf43cd401f5e94079bfafd29
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254393699060) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e3ac1e000e000e6480000e3ac1e000118e8e080003e31d6100000190e08079800050e000fd7c7586b7abfafedd000e01c75866a4bfafedd4dea3ebfb76b7a8fafedd4deafebfb740000e31d61
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4debd7f6efeb7af5fdbbfadea01f6efe6a4807dbbf4dea01f6efe6a4f5fdbbf4dea0001a3c003be319ea9a920001a3c003f5fac4e01e7d7c5518003807ac4e000e38c67aab7a800068f
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655514197725) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3afe807d7c6238c7af880717f5e3ebc0018000), (unpackWindows 9 3 5 0x5eb7526f5bd537a80f33cd535240038000), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254393699060) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655514197725) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 14085427497
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe01c71654ea8003db573aa000f6d40798003c29739c000ebb000000032019a92000f6d66a70003aec01ec000e38000b00718e0755a000060000000001803cd4000060149680001803cd4000d3114e70003aec
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cea800068f9a920001a3d4ea800068f739c01edd5a6a7007b756539c01edd580038e319e201e601c55180000e38b1e3cd401edc98079800050e00000190e080004638382000e000e6480038078b4e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1ceaa9d501e6e7394e74d4e3cd535240038000), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 14085435497
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe01c71654fa8003db57bea000f6d40798003c297bde000ebb000000032019a92000f6d66a78003aec01ec000e38000b00718e07d5a000060000000001803cd4000060149680001803cd4000d3114f78003aec
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7807b7d79a9e01edf5d4f7807b7d77bea0001a3e6a4800068f53ea0001a3cf35007b7a7000e01e2d380000e38b1e01e601c5518079800050e00000190e080004638382000e000e6480038e319e2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1efaa9f501e6f7bd4f7cd4f3cd535240038000), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 15429283497
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb00739e0ab20000e7c007b00039e03d58000d73375600035ccab20004e7818bf00009903d580001730f560000180000000006018b40000180dd58000163375600005cc
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4e7838201ea000183aac58013c79000e01cf1640000e73c5900000190e0b7560073c413d5809cf10407a8003c310000000c806ac58003e213d5801cf1077560273c41
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698525348353) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7a801364eaeea004d93aac58004f3e01eb39e36cabbace78db2aeea000d93b756007c82e01ea39e36cb756027882e000039e2c78f56027882e3d5801f20babba8e78db2
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab16000100eac5800078f000e39ceb88f5d8e73ae2dd7639ceb880038273ae23d7609ceb88f5d8073ae2aeea01cd9380038078b56dd7601ceb8b75d8273ae2
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939539090) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 9 3 5 0x6ebb3d775dd407aeeac3d59562c0038000), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698525348353) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939539090) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 15493283497
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62d000008058b7800020101ec000e782ac800139e0002c01ce78375600005cc3d58000d7318bf000099000000000600f5600001803d58000173375600035cc
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17da800038200000190e08e738000382a9ce0000e0bb538000382000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c79
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac58004f3e01ea004d93b756027882e01eb39e36cabbace78db2000039e2c7aac58004ea201ea00018398be8000a92000e000ea48f56027882e
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac58000403ab160001e3c0038e73ae23d7639ceb8b75d8e73ae2000e09ceb88f5d8273ae201ea01cd93abba807364e000e01e2d5b75d8273ae2
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005000791630) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82281346) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 14 3 5 0x18beeebb3d76bed6bba80f5dd587ab2ac5f6a7a9ce739c0038000), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005000791630) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82281346) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 15557283497
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62d00000e08e73800038241ce0000e096838000382000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a801364eaeea004d93807ace78db2aeeb39e36caac58004e3e000039e2c78f56027882e000139e0e0807a800060e000e000ea4b756027882e
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3cf5d8e73ae2dd7639ceb8aac580004033d7609ceb8b75d8273ae2aeea01cd9380038078b56000e09ceb880038e73ae2
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 13 3 5 0x6ebb3d775dd407aeeac3d59562d8b42d0741ce739c0038000), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 15621283497
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000ea480000064382000139e0e0807a800060e000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c203tll c203tlr
noncomputable def c203trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe01e2d5abba801364e01ea01cd93abba807364eaeeb39e36caac58004e3e3d5809e20bb756027882e01eb39e36c807a801364e
noncomputable def c203trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3d684000040362d0000100eac580004033d7639ceb8b75d8e73ae23d7609ceb8b75d8273ae2000e39ceb890840000403
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942095074) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15174430) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 12 3 5 0xdd767aeebba80f5dd587ab2ac5b1685a1084200038000), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trl.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trr.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942095074) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15174430) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 15749283497
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x75cc0000cb547573000032d51d5cc000791441d73000002d51d5cc00000b541d730000844b1d5cc0002112c0000000000c0075cc0000030030b800000544075cc00079144
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1730b00055a810000000c41c09d5cc01555a490001c00d5698400000d555a61000000003100401d70000da315cc48001555a000180035556830b3c0000100475cc01555a49
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2027224618344) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1775700054c560075c00d53159775755569d325cc2c000480f801d700054c561d730055a48b9d5cc0156922e0075c0000303800070000d71200000355a607801d755569d32
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1731100001e235cc44000079edd5dd0d55576a5cc2c0000200d730b00000f0f7577405555da800070d55576a0001c00da617800070155576a1d77405555da875dd0d55576a
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412690526063702) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1431734018) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xd55405550035400150000c0000), (unpackWindows 9 3 6 0x1d5dd1d77577570075dd5cc1d731730b0001c0000), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2027224618344) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412690526063702) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1431734018) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 16133283497
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac800139e0002c01ce780f5600035ccdd58000d73007b00039e062fc0002640f5600005cc00000000600f56000018062f8000264375600005cc
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e080000e73c59ab16004f1c6ac58013c793d5809cf1077560273c4162de0000804000000320101ea000f0c40038073c59
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1697720041985) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a801364eaeea004d93807ace78db2aeeb39e36caac58004f3eab160013898f56027882e01ea00018380038003a92000039e2c7b756027882e
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3cf5d8e73ae2dd7639ceb8aac580004833d7609ceb8b75d8273ae2aeea01cd9380038078b56000e09ceb880038e73ae2
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82281346) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 9 3 5 0x6ebb3d775dd407aeeac3d59562c0038000), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1697720041985) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82281346) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 16197283497
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62d20000e08e73800038249ce0000e096938000382000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a801364eaeea004d93807ace78db2aeeb39e36caac58004e3e000039e2c78f56027882e000139e0e0807a800060e000e000ea4b756027882e
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3cf5d8e73ae2dd7639ceb8aac580004833d7609ceb8b75d8273ae2aeea01cd9380038078b56000e09ceb880038e73ae2
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 13 3 5 0x6ebb3d775dd407aeeac3d59562d8b4ad2749ce739c0038000), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 16261283497
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000ea480000064382000139e0e0807a800060e000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe01e2d5abba801364e01ea01cd93abba807364eaeeb39e36caac58004e3e3d5809e20bb756027882e01eb39e36c807a801364e
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3d694800048362d2000120eac580004833d7639ceb8b75d8e73ae23d7609ceb8b75d8273ae2000e39ceb892948000483
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942095074) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15174430) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 12 3 5 0xdd767aeebba80f5dd587ab2ac5b1695a5294a40038000), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942095074) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15174430) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c208M : Machine 4 := unpackMachine4 16389283497
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x760000355a17312000555687573000002d5075cc0000cb547573000032d5075cc0002512c75730000944b0c2e0000015100000000000c0075cc00000300311800000544075cc00000b54
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xc41c080000555687020000035556985730b00055a815cc4400156a0475cc01555a49757300555692400000000c40130b3c00001004c45f000004010075c000368c4000700355a61
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 103082710376) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5dd5c0015315801d700354c561d730055a4919d5cc015692460075c0015315801d755569d325dd5d555a74c875cc0156922e0001c00035c4800000d56981e75730055a48b9730b0001203e
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1730b00000f0f5cc4400007c9dd5dd0d55576a5cc44000481f9730b000009037577405555da800070d55576a0001c00da617800070155576a1d77405555da875dd0d55576a
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412690526063702) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2022929599502) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xd55405550035400150000c0000), (unpackWindows 10 3 6 0x7577475dd5dd5c01d75cc45d5cc1d731730b0001c0000), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 103082710376) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412690526063702) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2022929599502) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 16517283497
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ec000e782ac800139e0dd580001730f5600035ccdd58000d7319080000ea484200003a918bf000099000000000600f560000180ab200003a90f5600005cc
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ea00018380038003a92ab16004f1e40000064382000139e0e0b7560273c41000e01cf16407a8003c3162de000080400000032013d5809cf1040000e73c59
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953263584) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaeea01cd9380038078b5601ea004d93abba801364e01ea01cd93807ace78db2aeeb39e36c8f56027882e3d5800260bb756000982edd5809e20baac58004f3e
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x843a000120eac5800078f842000261daac58000483643a000120f75d8e73ae2ab2000261d80038e73ae23d7609ceb8b75d8273ae23d7639ceb899080009876
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942095074) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15174430) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 12 3 5 0xdd767aeebba80f58420c842ac86eac3d59562c0038000), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953263584) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942095074) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15174430) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 16645283497
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080788003a29000e01be9240000defa4901e4000df40009006f7d000000000600f1500001803c54000d2f00000003201
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a920001a3c078806f53e000e01d25180038def8d201e200014380038003892525a0000e0800000643820000f7d0e080000df491e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1293724681090) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 9 3 5 0xf1525a78aa2a4a5a769ce739c0038000), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1293724681090) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 18053283497
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00703cc3f33fcc3c03f000c303003c33f0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbfc130cbc320f073c1c304cc1f304fc1
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30ef3c8ff23ccbf3233cbff2
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3ff33bfce300fc3f
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 18693283497
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00703cc3f33fcc3c03f000c303003c33f0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbfc10ccb3320f073c1c304cc1f304fc1
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3830ecc38f0effc8c0e33cbcf23fcbc0e
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3fff38c33f0cfc3f
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 20485283497
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38071b51000038c6d4400a00718d80000000c8040798003b293cd40065ef0f3500034c400000000600f3500001803cd40035e9007a00038d8
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a9e000339c0038e319da9a920001a3e6a78000cb7000038da8780798071546000118d8e08079800050e000e000e6480038076a4e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x1e679a80038000), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 21765299497
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe31c5939ce0000e0a6a70000d353cd40035c940798003c29000e01c716400b00718e053b40000804f3500034c400000000600f35000018001ec000e3800000003201
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a70004aea9a920001a3c0038078b4e000038e2c780798071546000e38c6788079800050e53aa00026480000064382acce0000e09d598000382000118e0e080038003992
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x14eabab301e73538f35566799ce739c0038000), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 21765307497
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aac01c638007b00038e0556c000e38000b00718e053b80000600f3500034c400000000600f350000180acd4000060373500034c4
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a9c000f1c40000e31c593cd438c71677350e31c595566000f0a40038071c593cd40035c97735000d72501e6000f0a66aa8071c59
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcd401e2aea7b9c638daa9a9c00038d8f350078aba000e000e6480000e38b1e000118e0e08079800050e55660001438079c638daa
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a920001a3c0038e319e23cf638c678b73d8e319e23cd438e2d5b7350e38b569ee601c55180038078b4e9aaa01e2d3a6aa80039e2
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1b9ecf3dcd559ee6aacc079cd4edcd479a80038000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 21765315497
noncomputable def c216tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6ac01af7ec83f281af7ec83eeaabfa2b486a00035e883ee97bfa2b46b30003aebc3ee8003426400381994a706a680000600000000006001a2000006000e50003324072a00035e88
noncomputable def c216tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x308010e34003202186a17bfab6072a2abfab6086a2abfab606b317bfa3546b32abfa3540e9aabf5ad83f29fd57ec80e997bf5ad80039fad9f1872a17bfab60
noncomputable def c216tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7336338226888) c216tlll c216tllr
noncomputable def c216tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x72d57bfb0c186d57bfb0c13f0dfd564a13f0c1af64a16ae5fd564a13ee801390a93ee800b5485001dfad8c9972d4003446900016cf2c39001c199385186d400344696ae41af64a1
noncomputable def c216tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x6b32abd81456b3001391493ee97bd81456b317bd81453eeaabd81456b32ac591010e7d7bf6d296b317c5910186d6abfb0c13ee97c591013eeaac591010e7eabf6d29
noncomputable def c216tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7891645870273) c216tlrl c216tlrr
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 212151353) c216tll c216tlr
noncomputable def c216trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x1d6cf3e5a001dfb64c7e86d4000344e001c190283672d4000344e001cca53e5a001c0031a120000c9c1c1e00027960e0200001840e0200012960e020e34000100e00016c61c1e
noncomputable def c216trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xe7d7b2950e0e7eab2950e86d6ab260e60e7c9c886ea0e7e2c886ea72d57b260e686d57b260e66ae5fd850d66ae41a250d63f0c1a250d63f0dfd850d672d6ab260e6
noncomputable def c216trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995385504918) c216trll c216trlr
noncomputable def c216trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x72d62c8733286d62c8733272d49c873326ae6ac56b223f0eac56b2286d49c873323f0c0136b226ae57c56b2286d5fd5991686d41af991672d5fd599166ae40136b223f0d7c56b22
noncomputable def c216trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x7545fd57aff9945fd57aff9901fd58af775441af7aff99441af7aff75001af8af799001af8af774a8000262f7484000160f995c000160f9948000262f7501fd58af7
noncomputable def c216trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995890132286) c216trrl c216trrr
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7890956949782) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7365869675869) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x1fd55b3eac55f16abf5efc1af7eb4ca50664013000c000), (unpackWindows 10 2 7 0x6b30fc33ee9ab986d5cb50e7c38d001c000), c216t⟩
theorem c216tlll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlll.values = true := by
  decide +kernel
theorem c216tllr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tllr.values = true := by
  decide +kernel
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7336338226888) c216tlll c216tllr (by decide +kernel) c216tlll_closed c216tllr_closed
theorem c216tlrl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlrl.values = true := by
  decide +kernel
theorem c216tlrr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlrr.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7891645870273) c216tlrl c216tlrr (by decide +kernel) c216tlrl_closed c216tlrr_closed
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 212151353) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trll.values = true := by
  decide +kernel
theorem c216trlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trlr.values = true := by
  decide +kernel
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995385504918) c216trll c216trlr (by decide +kernel) c216trll_closed c216trlr_closed
theorem c216trrl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trrl.values = true := by
  decide +kernel
theorem c216trrr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trrr.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995890132286) c216trrl c216trrr (by decide +kernel) c216trrl_closed c216trrr_closed
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7890956949782) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7365869675869) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 21765347497
noncomputable def c217tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8ee01a366a03f201a366a096d0003466800381994a708f080035e8c0e5000332403ee80034264000000006001a2000006008e48000060082d00034668
noncomputable def c217tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x399ad9b108f091b39f4c96d29b3a6c00e991b35ad80e9a9b35ad882d11b3a6c096d11b3a6c03f219d366a03ee91b39eb43eea9b39eb482d29b3a6c0
noncomputable def c217tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9818728523424) c217tlll c217tllr
noncomputable def c217tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f0800ba0bd3f041a350d1001c19938513ee800b5485001d9ad889900016cd2c39831c0033449000000308010e3400320210000ca52c39971c0033449
noncomputable def c217tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f091bd7d3d3eea9bd7d3d0e7d1b36d210e7e9b36d213ee91bd7d3d971d1b360e1831e9b360e13f059d350d18f2d9d350d1831d1b360e1971e9b360e1
noncomputable def c217tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9838723813585) c217tlrl c217tlrr
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732294476) c217tll c217tlr
noncomputable def c217trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1c1902836001cca53e5a00016c41c1e831c000242e971c000242e0e34000100e001c0031a1200001840e0200012960e0200026960e020000c9c1c1e
noncomputable def c217trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f051bd8efa8f2d1bd8efa971c1a384f6831d9d384f6971d9d384f60e7c5aa82ea0e7debe82ea001d9b64c7e0e7c19974963f0400b8eaa831c1a384f6
noncomputable def c217trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7898742362) c217trll c217trlr
noncomputable def c217trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f059b0691e8f2d9b0691e971c5d0970a3f0419a691e8f2c19a691e831debe970a971debe970a8f2e9bd8efa0e7d1a891060e7e9a89106831c5d0970a
noncomputable def c217trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x753d9d37acf853d9d37acf84bc000160f753c1a37acf853c1a37acf0e7d9ad75368f2c00b8f42971d1a8712e831e9a8712e971e9a8712e7484000160f
noncomputable def c217trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9010063896878) c217trrl c217trrr
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4331101064954) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732941117) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x19d35b369bd46f69b346cd9ad32941a3066400b000c000), (unpackWindows 10 2 7 0x8f2e5c7831e3c23f04fba0e7c38d001c000), c217t⟩
theorem c217tlll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlll.values = true := by
  decide +kernel
theorem c217tllr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tllr.values = true := by
  decide +kernel
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9818728523424) c217tlll c217tllr (by decide +kernel) c217tlll_closed c217tllr_closed
theorem c217tlrl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlrl.values = true := by
  decide +kernel
theorem c217tlrr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlrr.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9838723813585) c217tlrl c217tlrr (by decide +kernel) c217tlrl_closed c217tlrr_closed
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732294476) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trll.values = true := by
  decide +kernel
theorem c217trlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trlr.values = true := by
  decide +kernel
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7898742362) c217trll c217trlr (by decide +kernel) c217trll_closed c217trlr_closed
theorem c217trrl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trrl.values = true := by
  decide +kernel
theorem c217trrr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trrr.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9010063896878) c217trrl c217trrr (by decide +kernel) c217trrl_closed c217trrr_closed
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4331101064954) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732941117) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 21765395497
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf35001bad5000e01c7164f35000d7a501e6000f0a4f35001babd01ec000e38000b00718e000000000600f3500001803cd4000d3100000003201
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a78000db79aaa00037bc0038078b4e000e38c678a6a4800068f000e000e6480000e38b1e00000190e08000463838201e600014380798071546
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x1e679a80038000), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21765411497
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1dc0000d1800074df8cf7ca074ca3df5d53c1d3280003251000003df6d91c0000000000c0074ca0000030000001f5cf0c0001d300d3df28
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf7d73d9400078cf7db4d1d328f7e33d5401d30000e029000000003100400005cf0c4011d328000d3c94000734f7db4d
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 120262513024) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d73c34c4801d37d73ca0e0001c00034c4800004518070200000345181c400000031070200000f0c41c0801d300000a0e
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6633df5dbd32958cf7e35f00064d3df5dbd328900000d0f0074c00d12918000700381c4e0001c34514e09329534f7e35f
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219683870) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30068203633) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xf7e38cf7cd3df3df5c345100345f8cf7d73c034f0003573c30000c0000), (unpackWindows 4 3 6 0x74c74ca0001c0000), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 120262513024) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219683870) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30068203633) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 21765419497
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b56af8e0002c01c638007b00038e001ec06be38007b36af8e03cd406bd310f3536af4c400000000600f3500001803cd4000d310f3556af4c4
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79d6afc29000e01c71640798003c2901e606bf0a4079b6afc293cd406d5e94f3536b57a5002d57c638000000032013cd40035e94f3556b57a5
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3009353952) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79807154601e6d7c55180038003992000038e2c780003e38b1e00000190e080004638382000f57c71640000e31c590000f8c7164079800050e
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a935ad6afe6a4800dabf9a9206d6afe6a4b6b5abf000e38c6788003be319e2000e01e2d38003b5f8b4e000f57e2d3a6a4800068f
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32705025350) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996088921) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5ab6b5036af8c4718d5f16be201c6b57b6af035e00340018000), (unpackWindows 4 3 5 0x1e679a80038000), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3009353952) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32705025350) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996088921) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 23173283497
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003cc0f00fcc3c03f000c303003c33f0
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb3c13f07fc13307cc1c0040c1c3043c1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3bff2f03830e33cbcf2ccc8f32fcc8ff2
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc0330fccff0f3b3ce033b0cef33bfce
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 23813283497
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003cc0f00fcc3c03f000c303003c33f0
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3c13f07fc13307cc1f0040c1c3043c1
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c38c0ef03830ef3c8ff23ccbf3233cbff2
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3330fccff0f3b3ce033b0cef33bfce
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 24709283497
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f3c03c0fcf003f0000c3c030303c00ff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8033203cc833c1f3ff000c13c3040fc1
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00cf3ce3ff380f0e0ffc8f00e0cc38f0ce
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33fff3fff30ff3ff0f303ff03ffc3ff
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 25029283497
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x98e34617c000000003100400160034d3680002408d185f000097e34617c1d53000032d30000945f661640000000000c00754c000003001d574000f851001d60000d368
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c34d355a800000d36961e0075400d331380007003696560000134da1c0801d500000c0e0001c00d3696400000d34da590000000c41c0800070000d512
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339717681) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x98517e38d1c01d500f45d3355d8400008cfc02610008e34700001f8d17c9c00008e345f2700002345f240d530b00000f0f0000117d9647c754c0003d12f
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2638e3461c000945f8d1870002408e3461c00097e38d18700986345f8d9c01d502345f7700985f8e38d1c02618e38e3470001e345f655c755d0008d187
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2615672365895) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2107001091) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x238e37e38c08e345f8c00238d17d17d90d34c00d38e345f8d102344000f0000c0000), (unpackWindows 6 3 6 0x1d57401d51d53000090001c0000), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339717681) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2615672365895) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2107001091) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 25349283497
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffc00fc00ff0000c3c030303c3c03c
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e0c3c833f20ffc803323c30433c103f040f32
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f3cfcc0ff33ffccffce03c38f0ce3cf3b3033
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffff3ffc3fffcfffcf3ffcc3ffc3ffccffc0fff
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 2565315537
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38c7564e738000382000e34e6934f46000372501e6000f4a40038071d596398000080407b00038e8002c01c63a00798069ca800000000600f3500001803cd4000d3100000003201
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa31c000183c07a0069667000e01ead3a8c70004eb201e601c55180038e319ea000e000e648079800050e63ba00026480000064382ecce0000e09dd98000382000118e8e080000e3ab1e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e201a40018000), (unpackWindows 11 3 5 0xc77407a3bb301e74638f46766799ce739c0038000), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1285355537
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380f0f3c338330e03c38f3ce0ffc830f20cfc803320cf343fcd03cc8f00e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2565355537
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3cf38ffce03c38f00e0cc38f0ce0cfc80f320c3c83fcd03f0433cd00cc83ff2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 7685355537
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc3c3f0333c0fcf000fc3cf30303c00c30000c3c030f30c0f0f0
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ff000c1f03f3ccfcf0ff3c03cf30f3cff003fc0cff03ffc3cf3c
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c833f200cc80f320c3c8ffc10cf340fc13f30433c10ff043fcd
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce03c3cf0ce3f338f3ce03c383f0e3c038fc0e0cc38ff0e
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 8965355537
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfba629140788003e29000f8a629140006298201002c01bdfc000000032010001ba60804f1500034bc9fe601b76a3f3500036b401e201a76a000000001803c540000603f3500036a48fe601b76a007b00037f0
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ee98892000e000e248003e2988920000f7f0e08000006438200014c10e08078800050e000e01bf964f1f8dbba4dfcfe36ee934f1fee98a4d3c7f8a62937f3fe298a4dfcffba629340000defe59
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 953399877) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9fe69dd3f88078a774fe28fe69dd3f8a3f9d314fe2fcfe36ee748078d314fe29fe74c53f8bf3f8d3b9d2fcffba62748f1f8d3b9d2fcff8a62748078806f53e000e01f2d18f1fe2989d23c7fba62748f1f8dbb9d2
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27f9b774c7f01e2ddd31fe3f9b774c7f8fe74c531fc0002774c1f01e34c531fe7f9d314c7f000e37be3ca3f9806d56e9fe601b55ba3f9806956e8fe6ddd3f8a7f9b774fe29fe601a55b80005314c1f
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32404623330) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14666526) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0xdbb1a77ba6314c37744ee94c506f7806f00da01a40018000), (unpackWindows 7 3 5 0x1f9fcf1fcff38fe603c40038000), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 953399877) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32404623330) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14666526) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 10245355537
noncomputable def c231tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0c0f0f03c0f0f033cc3cf30000c3c03003cc000f0
noncomputable def c231tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3f03cfc3f3f0ff3c003f0333c3ccf03f3c0c3f0
noncomputable def c231tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c231tlll c231tllr
noncomputable def c231tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307ccfcf0ff3cffcf00f3cf3cf3fc0fff0fffc3c0fc
noncomputable def c231tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0433c13cf07f3c13f307fcc1fc3040cc10f30403c1
noncomputable def c231tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c231tlrl c231tlrr
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c231tll c231tlr
noncomputable def c231trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8ffcdfff340c323cf37f3cd3ff07ffc10cf343fcd
noncomputable def c231trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038fff23c0380c0e0cfc8f3f20fcc830f20f3c83ff2
noncomputable def c231trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c231trll c231trlr
noncomputable def c231trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3383f0e3fc3bff0e3cc3bf30eff038030e0cc380f0e
noncomputable def c231trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c0f0f0fc3cff0ffcf38ffce3f33bfcce3cf3bffce
noncomputable def c231trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c231trrl c231trrr
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c231t⟩
theorem c231tlll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlll.values = true := by
  decide +kernel
theorem c231tllr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tllr.values = true := by
  decide +kernel
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c231tlll c231tllr (by decide +kernel) c231tlll_closed c231tllr_closed
theorem c231tlrl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlrl.values = true := by
  decide +kernel
theorem c231tlrr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlrr.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c231tlrl c231tlrr (by decide +kernel) c231tlrl_closed c231tlrr_closed
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trll.values = true := by
  decide +kernel
theorem c231trlr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trlr.values = true := by
  decide +kernel
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c231trll c231trlr (by decide +kernel) c231trll_closed c231trlr_closed
theorem c231trrl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trrl.values = true := by
  decide +kernel
theorem c231trrr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trrr.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c231trrl c231trrr (by decide +kernel) c231trrl_closed c231trrr_closed
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 15365355537
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f3cf38ffce03c38f00e0cc38f0ce0cfc80f320c3c83fcd0ff0433cd00cc83ff2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 16645355537
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380f3f3c338330e03c38f3ce0ffc830f20cfc803320cf343fcd03cc8f00e
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 20485355537
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f03cfc0fcf000fc0c3f03c3c00cf0000c3c030303c0ccf0
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c307ccfcf0ff3cffcf00f3cf3c33fc3cff03ffc3c0fc
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf20cfc8033203cc830f23ff0433cd0cf040fc10ff043fcd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcfcce3cf38ffce0fc38ff0e3c038330e03c38f0ce
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 21765355537
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f003fc003f030fc3c3f03c3c0ccf0000c3c030303c0fcf0
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c307c3fcf3ff000c1f3cf3c0fcf3fc0fff0f00f3ccfc
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf20cfc8033203cc830f23ff0433cd0cf040fc10ff043fcd
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcfcce3cf38ffce0fc38ff0e3c038330e03c38f0ce
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 23045355537
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0c3f03cfc0f0f0000c3c030303c003f0
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c13c307c3fc3ffc3c03cf03f3cffc
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc830f2033c803320ff0433cd0ff340f32
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcf3ce3ff383f0e3c038330e03c38f0ce
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 2565395537
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38c7564e738000382000e34e6b34f5600037a501e6000f4a40038071d5963d8000080407b00038e8002c01c63a00798069ca800000000600f3500001803cd4000d3100000003201
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab1e000183c07a8069667000e01ead3aac78004eb201e601c55180038e319ea000e000e648079800050e63fa00026480000064382ecce0000e09fd98000382000118e8e080000e3ab1e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e201a40018000), (unpackWindows 11 3 5 0xc7f407abfb301e7563cf56766799ce739c0038000), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 15365395537
noncomputable def c238tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x82b9ac96a7877080037e8c52b86c96a7882b86c96a7852b9ac96a7852b80001a1082b80001a10000000006001e20000060052500001a100e600034648
noncomputable def c238tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xeec1bf5b0800401a372c800406c96ad80041ac96ad80ec24b592908ef06c96a988aa800d929042724b592908aaa4b592908ef1ac96a98
noncomputable def c238tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4565551125136) c238tlll c238tllr
noncomputable def c238tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x11b9344142a400d4851000000308010e3c003242100024b53441522c0000801525c00008010eedabf5b08770800d7f24770a4b57f24825c0000801
noncomputable def c238tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b064b548b942a400d48b98b0400d48b942a64b548b983146c93ca95315ac93ca98e846c94c718e85ac94c7153146c93ca98315ac93ca9
noncomputable def c238tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7543678049) c238tlrl c238tlrr
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1025536645896) c238tll c238tlr
noncomputable def c238trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1840e020001a9a0e02831400d832553164b5832583164b583258e8400d52fd8e864b552fd001dfad8eed0f1e4b548f18e8400352fd531400d8325
noncomputable def c238trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1d1b9766a42a40045c5e8b040045c5e001e4b5766a00024b6201e42a4004282e0e3c000100e001c0031e1200011b2201e001c192303e
noncomputable def c238trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 479858178) c238trll c238trlr
noncomputable def c238trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x42a649e5d168b0649e5d1683146a455065315aa455068315aa455060eedac984d60eec1a384e68e846a438a68e85aa438a60eec6c984d653146a45506
noncomputable def c238trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b05ac98ad742a46c98ad78b046c98ad742a5ac98ad70f1c1bf42b70f1c6bf42b742a4000160f42a40002e378b040002e370f1dabf42b7
noncomputable def c238trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7963173150) c238trrl c238trrr
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1038923233414) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7965600961) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x1ac91b25abf1afc1bf46e64b5068c00d000c000), (unpackWindows 10 2 7 0xf1e0c553162c10eed0a98e8438f001c000), c238t⟩
theorem c238tlll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlll.values = true := by
  decide +kernel
theorem c238tllr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tllr.values = true := by
  decide +kernel
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4565551125136) c238tlll c238tllr (by decide +kernel) c238tlll_closed c238tllr_closed
theorem c238tlrl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlrl.values = true := by
  decide +kernel
theorem c238tlrr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlrr.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7543678049) c238tlrl c238tlrr (by decide +kernel) c238tlrl_closed c238tlrr_closed
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1025536645896) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trll.values = true := by
  decide +kernel
theorem c238trlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trlr.values = true := by
  decide +kernel
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 479858178) c238trll c238trlr (by decide +kernel) c238trll_closed c238trlr_closed
theorem c238trrl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trrl.values = true := by
  decide +kernel
theorem c238trrr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trrr.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7963173150) c238trrl c238trrr (by decide +kernel) c238trrl_closed c238trrr_closed
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1038923233414) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7965600961) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1285435537
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c307cffc00307c3fcf03f003fc03ff0fff03cfc00ff03c3c00030f00c0c0f000fc3c03c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf3cf38ffce03c38f00e0cc38f0ce0cfc80f320c3c83ffd03f0433fd00cc83ff2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c240M : Machine 4 := unpackMachine4 3845435537
noncomputable def c240tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f003fc0f0f0000c3c030303c003f0
noncomputable def c240tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307cffc00307c3fc003f3c0fc00ff00ffc
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c240tll c240tlr
noncomputable def c240trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc830f20cfc8033203f0433fd0fff40f32
noncomputable def c240trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0fce3ff3803ce0cc380f0e3c338f3ce
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c240t⟩
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tll.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlr.values = true := by
  decide +kernel
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trl.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trr.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 7685435537
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f03cfc0fcf000fc0c3f0303c0f0f0000c3c03003cc0ccf0
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c307ccfcf0ff3cffcf00f3cf3c33fc3cff03ffc3c0fc
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf20cfc8033203cc830f23ff0433fd0cf040fc10ff043ffd
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cfcce3cf38ffce0fc38ff0e3c038330e03c38f0ce
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 10245435537
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fcf3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 14085435537
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x307cffc0fff033fcf03f3c3fc03ff0fff03cfc00ff03c3c00030f00c0c0f000fc3c03c
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcf3ce3ff380f0e3c038330e3c33833f203cc830f20fff433c103f0433fd00cc83ff2
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 15365435537
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fff3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 20485435537
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fff3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21765435537
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fff3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 133331597
noncomputable def c247tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0fc30f0cc00c30000c3c0303c0c3cc30
noncomputable def c247tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc003f030fc0ccf03fcc0c0f0f03c3ccf0
noncomputable def c247tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c247tlll c247tllr
noncomputable def c247tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f3c33cf3cf3cc3c33fc3cff0f00f0033c
noncomputable def c247tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0433c13cf04f0c1f0ff3cffc00304fcc1
noncomputable def c247tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c247tlrl c247tlrr
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c247tll c247tlr
noncomputable def c247trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03340f0df3c34030d3ff07c00df3037c30d
noncomputable def c247trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c80f320c3cbcfcdf33343ccdf0f340332
noncomputable def c247trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c247trll c247trlr
noncomputable def c247trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc380f0e0fc38330e0ffc8f00e3f038f30e
noncomputable def c247trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cfcc33cf0cf0c33f338f3ce3ff380cc3
noncomputable def c247trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c247trrl c247trrr
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c247t⟩
theorem c247tlll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlll.values = true := by
  decide +kernel
theorem c247tllr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tllr.values = true := by
  decide +kernel
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c247tlll c247tllr (by decide +kernel) c247tlll_closed c247tllr_closed
theorem c247tlrl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlrl.values = true := by
  decide +kernel
theorem c247tlrr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlrr.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c247tlrl c247tlrr (by decide +kernel) c247tlrl_closed c247tlrr_closed
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trll.values = true := by
  decide +kernel
theorem c247trlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trlr.values = true := by
  decide +kernel
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c247trll c247trlr (by decide +kernel) c247trll_closed c247trlr_closed
theorem c247trrl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trrl.values = true := by
  decide +kernel
theorem c247trrr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trrr.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c247trrl c247trrr (by decide +kernel) c247trrl_closed c247trrr_closed
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 133411597
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f00ff03ffc3c03c3c3c003f0000c3c030303c0f3f0
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd03f07c03df03f4f0c103ff3cffc0030433c1
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff203cc830f20cfc83ffd0cff40ffdf3ff40332
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc33c30cf3c303f0cf3ce0cc380f0e3c338ffce
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14341283597
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01c6d440000e31b51002801c6360000000320101e6000eca678d80006b43cd4000d312787800048c00000000600f3500001809e360001a9007a00038d8
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf3c0009dbf3cf000377bc0038e319da3cf0000de9c0798069c2b000038da8780798071546000118d8e08079800050e000e000e6480038076a4e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x3cf003cc0038000), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1669283597
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1cff00c13307f3c0cf333c3cf30fc
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38cf23f07fc10cc8ff2
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfff0c0cf333fcc3ff380c3330cfc3
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 4229283597
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf04f0c100f07cffcf03f3c3fc00304333c03fc3c03c303c00030f00c000f000fc03f3c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333cf3c33ff0cffce3c338f3ce3c30c330e3c038030e0cfc8033203cc830f20ffc80f0e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 5509283597
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc3cff0f0fc003f030fc00ff0333c0c0f0f03c00330000c3c03003cc3ccf0
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf040fc10330400c13c30433c1f0ff3c0fcf33f3cf3cf0cf0333c0fcf3cffc
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc38f0ce03c38330e3cc383f0e0ffc83cf20cfc80f323ff0403320c3c8f00e
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f0333cffc33cf0c0fc300c3c0cc33f30c00c33cf38ffce3c30c03c3
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 8069283597
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cc3c03f0cfc333000c30300cc00f0
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cfc3030ccc3f30ffc3
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 9349283597
noncomputable def c254tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c549ebd2f0f153def4bc3c55d7bd2f0f15006f4bc00000000600f1500001803c54000d2f0f150def4bc
noncomputable def c254tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2837bdf8007a00037e0002801bdf80003bd3a9c43c54f4f52f0f15753d4bc000e34ea710003f53a9c4
noncomputable def c254tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036443178172) c254tlll c254tllr
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c7fd4f70c4f1f8d3dc313c7ef4f70c40006a762018fd89ea7ba0000000320101e2000f0a63f63de9ee88fd801a7ba23f60de9ee83c68f4f5f8000a75ef7e001e89ebdf80f1a0d3d7e03c69d4f5f823f675e9ee8
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2749298656) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e3d7bd4f80788def53e01e2f7bd4f80003df8a1e000fa9da2480000df8a1e01e201bd4f8078800050e00013b10e080003df838201e29ebf1440000defc510000f7bf144003f5efc5100000190e080038003892
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e29ea74ac078bde9d2b01e3d7a74ac0788069d2b01e29ee29f80002753b1f01e237a74ac003bdef8e201e29d4ff680038def8e23c7ef4e99380038078a46000fd7e2918f1f8d3a64e3c7fd4e9938003f5ef8e2
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32388085054) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981905) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xea7af4f469ef53a7a7434eb53b27534f5fd7bdef78def00de9ea7af4bde91bd201a40018000), (unpackWindows 4 3 5 0x3c7e03c40038000), c254t⟩
theorem c254tlll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlll.values = true := by
  decide +kernel
theorem c254tllr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tllr.values = true := by
  decide +kernel
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036443178172) c254tlll c254tllr (by decide +kernel) c254tlll_closed c254tllr_closed
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2749298656) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32388085054) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981905) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 10629283597
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cc3c03f0cfc333000c30300cc00f0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cfc3030ccc3f30ffc3
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 11909283597
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233c83c13f07fc10304cc1fcf30fccff3cc1
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30c0030c0c0c3fc3bccef03830e3c3bfce
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30fff0c00f303cf0f
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 14469283597
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1cff00c13307f3c0cf333c3cf30fc
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38cf23f07fc10cc8ff2
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff0c0ff33ffcc3ff380c3330cfc3
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 17029283597
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cc3c03f0cfc333000c30300cc00f0
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38ff2ff0433233c8c0e
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff0c0ff33ffcc3ff380c3330cfc3
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 18309283597
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff04cc1f3043c1c3f33fcccf0f3cfcf00c1
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03030fcceff3bc030c38f0e33c8ff2f03bf0e
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff30ffc3ff30cfc3ff0cf3f
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 20869283597
noncomputable def c260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc1cff0ffcfcf30fc0ff3ffc
noncomputable def c260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c260tll c260tlr
noncomputable def c260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce030cf0efc3bcce3fcbc0eff0433233c830e
noncomputable def c260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfffff0c0fff30c3c33f0ccff
noncomputable def c260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c260trl c260trr
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c260t⟩
theorem c260tll_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tll.values = true := by
  decide +kernel
theorem c260tlr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tlr.values = true := by
  decide +kernel
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c260tll c260tlr (by decide +kernel) c260tll_closed c260tlr_closed
theorem c260trl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trl.values = true := by
  decide +kernel
theorem c260trr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trr.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c260trl c260trr (by decide +kernel) c260trl_closed c260trr_closed
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 22149283597
noncomputable def c261tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc3cff030fc3c3f003fc0ccf0f33c0c0f0000c3c030f03c003f0
noncomputable def c261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0433c1f3ff000c13c307c0fcf33f3cf3cf0cf0333c0fcf3c3fc
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c261tll c261tlr
noncomputable def c261trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc38f30e0cfc83ff23c0380f320c3c8ffc103f043fc100cc83cf2
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc3033fcf0c33f30cf3c33f338f3ce0fc38ff0e3c338ffce
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c261t⟩
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  decide +kernel
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 23429283597
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c10ff33fcfcf00fcc3f00c1
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0f38f0efc38cce3fcbc0e0cc8cf20fc830e
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffc303fccfff30c3c3ff380c3330cfc3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 24709283597
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cff00c13cf3f3cc3f0cc1
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c263tll c263tlr
noncomputable def c263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fcceff380c30c38f0e33c8ff2f03bf0e
noncomputable def c263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cfc3ff0ccff
noncomputable def c263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c263trl c263trr
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263trl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trl.values = true := by
  decide +kernel
theorem c263trr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trr.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c263trl c263trr (by decide +kernel) c263trl_closed c263trr_closed
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 453331597
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4e13952de558001da0000d1704e13832de558074cc79544b441d330b7952d11384e44b795601d33114512d1074cc00344b441d33034512d1000002de6171c0000000000c0074cc000003001d33000032d1074cc55144b44
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1c00d171a400000d145c690001d12de613474e12de55c390001c32de6134000754b7984d0000185c8100474da2de551700000000031004001a5514517000068345145c0001a4514517000769e55145c001d30000dc31
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111672578416) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x74c3451311801d345144c460074de617848800000d171a1e00001145c687801d300344c460001c00034c480000451707020074c000030380000003107020001d545171a401d379545c690000172041c08000761721312
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x74d544b78cc01d37952de330074c344b78cc00007985c8030074c00cb78cc01d34512de330001d54514dc800070d1453720001d14514dc8000755171a4e0074de5513118000700371a4e1d384b798397801d379571a86
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2007177120838) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1158962281) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x152de44b7832de2de61e6172de55e5515514514510d14400d17952d544b4512c344b0032d85c80000c0000), (unpackWindows 4 3 6 0x1d38401d30001c0000), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111672578416) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2007177120838) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1158962281) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 8261283597
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f03f0cfc003cccc00f000c30300cc30f0
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f040c13307cc1fcf30fc0cf333c3cf33fc
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0ff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccfff0c30f330fcc33f0cf0f
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 21061283597
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13ff3ffcf3f03fccff00c1
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0ff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcfffff0c33ff30c3c33f0cf3f
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 8389283597
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307ffc0304cc1c3f3cfcccf0f3cfcf33fc
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33830e3c3bf0e33c8ff23f07fc10ccbc0e
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3fcfff303cccf3f3cc0cf
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 21189283597
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f303cf0f30fcc3c03f000c303003c33f0
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07ffc0ff33fc3ff00c1
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce3c3bf0ef33bc0e0cc8cf23fc830e
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffff3f3cc3f33fcccff
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8581283597
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f03f0cfc003cccc00f000c30300cc30f0
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f040c13307cc1fcf30fc0cf333c3cf33fc
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cf333fccff03cf0f3fcfff3303ff0f
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 14981283597
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01c6d440000e31b51002801c6360000000320101e6000eca679d80006b43cd4000d312797800048c00000000600f3500001809e760001a9007a00038d8
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf3c8009dbf3cf200377bc0038e319da3cf2000de9c0798069cab000038da8780798071546000118d8e08079800050e000e000e6480038076a4e
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x3cf203cc0038000), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 21381283597
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f303cc3f0cfcc3c03f000c303003c33f0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c1cff0ffcfff0cc1
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fc3bcceff3830e33c8ff2f038f0e
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fccff3ffcccff
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 2309283597
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fccfc303c03f30f000c303003c03f0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333cfcf30fcfff3
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 4869283597
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00f000fcf03f003f0000c3c030303c00ff0
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f04f0c10cf043ffc0cff00ffcf3ff000c1
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ce0cc380f0e3c3383ff203cc830f20cfc8f00e
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff33ffcc03f303f38ffce3c3ccf3f3
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 6149283597
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc03fc3c03cf03f0c0f0000c3c030003c003f0
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc833c103f04f0c1f3ff03ffc0030403c1
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf380f0e3c338f00e0c3c833f20ffc8330e
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3cfff3000ccf0f33cfcc000f
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 8709283597
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc1cff0ffcfcf30fc0ff3ffc
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce03ccf0efc3bcce3fcbc0eff0433233c830e
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcfffcc0cff3cc3f33fccccf
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 11269283597
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333cfcf30fcfff3
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 12549283597
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fc1ff043323307cc13ff3ffc03043c1
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0330ccccf3fc3bccef03830e3c3bfce
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30fffcc00f303cf0f
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15109283597
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfccfc303cc3f30f000c303003c03f0
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f307ffc0ff33fc3ff00c1
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 17669283597
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc303cc3f30f000c303003c03f0
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff043c13f04cc13ff3ffc0307cc1
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcefc38ccef33830e33c8ff2f038f0e
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 18949283597
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f303cc3f0cfcc3c03f000c303003c33f0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c1cff0ffcfff0cc1
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcceff3bc330c38f0e33c8ff2f03bf0e
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fccff3ffcccff
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 21509283597
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 22789283597
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc13c30433c10fff033fcf3ff000c1f03f00ff0f00f0c0f0000c3c03000fc3c3fc
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcc0fff3c3ccf3ce3ff38f3f303c38f00e0cc3833f203cc830f20ffc8f0ce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 24069283597
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fcc3c03f000c303003c33f0
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f04fc1ff04cc13ff3ffc0307cc1
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cefc38ccef33830e0fc8ff2f038f0e
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffffcc3ff3ffc3f3ff38cf3f3ccff3
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 25349283597
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1093331597
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff0f00f3c3f003fc0cff0333c003f0000c3c030303c0c3f0
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc10ff04f0c100f0433c1f0ff3cffcf3cf3c0fcf33f000c1
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e03c3833f20ffc8f00e03cc830f20cf343fcd00cc83cf2
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc0cf33f3ccf3f33cf38ffce3fc38f0ce3f338f0f3
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1093411597
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd0cf040fc1003040ffcf3ff0f0c1f03f00ff0f00f0c0f0000c3c03000fc3c3fc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33cfcc0ff33ff38f0ce3cf38f0f30cc383ff23c03830f200cc80f320cfc80f0e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 8901283597
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cff00c13cf3f3cc3f0cc1
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcceff380f30c38f0e33c8ff2f03bf0e
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0fccff3ffccccf
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 21701283597
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 8483217
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03833233c8c3200c30010307c32
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 78883217
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00ff3233cbcf20ccb33200c00c1c304f32
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 142883217
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2f03bf32ccc8f3233cbc32c0c8c32c30403000040c100c8332
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 206883217
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b00333c8f32fccbcf20cc8c32f0cb0c100c00c100cb332
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 270883217
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00333cbcf2f03b3323ccb0c100c00c10ccbf32
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 398891237
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033400c00c0c30f0c300c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f038f32f334332cccbf32
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 398891257
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3040cdc33700c0007c3000c0c3000300c1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00ff3233cbcf20ccb332c0c8c32f0c8f32
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 398891277
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cd003300c00c0c30f0c00c1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 398891297
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cc103370c10c3330c0304cc1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e33cbcf2f038f32f334332cccbf32
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030f0033c3bf0e000c303
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 398891337
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00c3323337ccd33cb00c0307c3000c0c3000300cd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 398891357
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c01f0040c1003300c00c0c30f0c0001
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0ef0380030cc8cf200c8c32f0c800e
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 398891377
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccf2f03bc3200c8c320cc8ccd03040cd003003030c3c30c033ccd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 398891397
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000c30030c3c8f00e0000c00c10c334000c000c0f030300300332
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 398891437
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033403c00c0c30f0c303c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f038f32f334332cccbf32
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 398891457
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0f30fcc003cf0c033000c303030c3330
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c1ccf0c013c070c1
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bcf2003b00e3ccbf32f334332ccc8cf2
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c30c0f303030c003cc38f0efc3b003
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 398891477
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 398891497
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f3cbc0ec00ff320ccb3323cc8cf2
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 398891557
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f30733cc0f033c0304f30fcc3c3000c0c300cc003c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3fc3b003cc0fc0e0c383323337ccd33c8f0e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 398891577
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef038cf20cc80f2f3c8ccd03040cd00f003030c3c30c0f3ccd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 398891597
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0f334c33c003040cc13ccc0c03c000c0f03000cc0033c
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c30c30330fccc33cc3bc0030c3c83cf23c03bc0c3
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 398899217
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340c1c307c3000c0c30000400d
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00ff3233cbcf20ccb332c0c8c32f0c8f32
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 398907217
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ccdf3340cdc304cc1f3070cd
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3b00ef03bcf23ccbf3233c800e
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030f0033c3bf0e000c303
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1678915217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff03b003003ccf2ccc8f32fccbcf2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 14478915217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff03b00300fccf2ccc8f32fccbcf2
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c313M : Machine 4 := unpackMachine4 398931257
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cd3c33f0c0304f30fcc3c3000c0c300cc030c
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30fc0efc3b003fcc8cf2f3343323ccbcf2
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 398931277
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c3cc3f300c3033000c0c30f0c3330
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334cc1fc300c1c307cc1
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c8cf2f3cbf320ccb3323cc80f2
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030ff0e0c3b30e3c3b003
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 398931297
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30430c3c33f0c0cc0f3000c0c30f0c3f30
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c333cbc0e3337ccd0ccbf0e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 398931337
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c3000c3033c0c0cc0f3000c0c30f0c3f30
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30fc0efc3b003f33433203040cd3334cf2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 398931357
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30340c10037f0c0c30f0c0004c0cfcc000c0cc003030c3c303cc3c0c
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0fc0e33cbcf2fc38f32f0c833200c80cd3337ccd30cbf32
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 398931377
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32f3340320337f0c0304ccd0c30f30fcc3c3000c0c300cc0f0c
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3c00ff0e000c303303bcf2003bf320cc8f3233cbc0e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 398931397
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf300fc303f000cf00e3f0380c0300cc800c10c334fc30000c0f03000c3030f2
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 398931437
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc10f3c0033c00304ff30000c0f03003cc030f0
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c33c038ff0ef000c30f20f33403cd00cc83cf2
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 398931457
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc13cf3f3c0304f30fcc3c3000c0c300cc033c
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3fc3b003cc0fc0e0c383323337ccd33c8f0e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 398931477
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30433c3cf3f3c0cc0f3000c0c30f0c3f30
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ec00f30333cbcf23337ccd0ccbc0e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 398931497
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1033433c3cf3f3c0cc0f3000c0c30f0c3f30
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f303c30ccc3f03bf0ef33433233cb003
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 398931557
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30433c3cf3f3c0cc0f3000c0c30f0c3f30
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc3b003cc0ccf23337ccd0ccbc0e
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 398931577
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd0f33400c10330430cd0ccc0f330000c0f03000cc0033c
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc3f330fc0033030fc0c33c038330e0c3c80cf20f3c8f30e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 398931597
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd003040cc10c334f330000c0f03000cc0033c
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330fc0c30330cf30e0c3c83cf23c03bc003
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 398939217
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3c37f0df03400d303430d0c07f300007c3000c0c303cc00c1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3fc3bcf2f03b003fcc83323cc8c32f334032f0c8cf2
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 398947217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10334ccd0cc0f3000c0c30f0c3f30
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00f303030cf0e33cbc0e0c3bf0e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 1678955217
noncomputable def c329tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xc40100000751d4d0758073ca31341d5a18800001a75689d4d6001cf680008753580073da41d51d4d6000001c875341d600001cf41d5a274a073df3c000021d281cf7cf4d075474a073ca300000021200000000000000c000000010756203000001cf00000874a0000068000875358
noncomputable def c329tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x5880c41c080000008753907020000005a275391a400073c021d4e4690001cf75475391a400000000031070200000775689d58f401cf7c00087563d0073df41d51d58f401cf2907568643100000075341d587401cf2800008643100000700021d58f4000000021d4e469
noncomputable def c329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 126038885377) c329tll c329tlr
noncomputable def c329trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x70087533e4800001d689d4cf921cf7cf0000002a1800073c000874a4e0001cf75689d293873df3d341d58a8600000721d4e460f800073c002191f2a0001cf7568647ca800001c00000cf120001cf000000283800073d075620a0e0000077562033c4800001d47539183e
noncomputable def c329trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1d8008753424c000761d51d4d0930001cf00875669fc01cf28000020c770073ca41d5a231dc00073dd51d59a7f0073ca4d0756888c000000021d59a1f0000005a2756687cf7cf280000008030073df41d5a13e4801cf280000008030000004d0756200cf7cf29d4d07545b
noncomputable def c329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8153703354224530) c329trl c329trr
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 147995559682) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x41d5a241d5a100002175689d41d51d75341d00021d4d07564d07545a275375475300875351d4d021d4d041d588000008756203000003000000), (unpackWindows 6 4 6 0x73df1cf7cf0001cf0073ca000007000000), c329t⟩
theorem c329tll_closed : every (GhostNGram.checkLocal c329M c329S 3) c329tll.values = true := by
  decide +kernel
theorem c329tlr_closed : every (GhostNGram.checkLocal c329M c329S 3) c329tlr.values = true := by
  decide +kernel
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 3) c329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 126038885377) c329tll c329tlr (by decide +kernel) c329tll_closed c329tlr_closed
theorem c329trl_closed : every (GhostNGram.checkLocal c329M c329S 3) c329trl.values = true := by
  decide +kernel
theorem c329trr_closed : every (GhostNGram.checkLocal c329M c329S 3) c329trr.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 3) c329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8153703354224530) c329trl c329trr (by decide +kernel) c329trl_closed c329trr_closed
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 3) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 147995559682) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 2958955217
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f320334ccdf337f300307c3000c0c303cc30c1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f303c30c30ffc3b00333cbcf2f038303
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 4238955217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c830f20033430cd00cc83c303f0c0f030000c03030030c000c1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30300c3fcc0300c0cc3033000fc0033c0383c0e3f038cc03
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 5518955217
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0cc80c10334ccd0cc0f3000c0c30f0c3f30
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f0c30c3cf0f0c0f303f03bf0ec00c0c3
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 8078955217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0c030ff000cf00e3f03bcc0300cc800c10c3340c30000c0f0303f0c030f2
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 9358955217
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340010304f3000c0c30f0c3f30
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0cbccdf0340cd3334032
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c334tll c334tlr
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0fc30c00ff03c303000f003f03bf3233cbcf2fc3b303
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 10638955217
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230cbccd00cbc320337f300307c3000c0c303cc0ccd
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0fc30c303cc0c30f000fc0efc3800e33cbcf2303b003
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 11918955217
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbc0e3337ccd0ccbf300307c3000c0c303cc00cd
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30fcc0f0c3000f0030c0c00f
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 14478955217
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c10c334fc30000c0f030030c030f0
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0f03f3c0fc0030c3c8f00e3f03bcc03
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 15758955217
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0cc80cd3307cc13334f30fcc3c3000c0c300cc00c1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f030f0c30cff0030c0cf0ef03830efc3b303
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 17038955217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cd3337ccd3cc3f3000c0c30f0c00c1
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff0c30cfcf3fc00c303f3cbc0efc3b303
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 20878955217
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f200cc80f320f33403c10c33433cd3f3c0f0f0033c0f330000c0f0303fcc000c1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3ff0cfc0f3ff00ffccc3f0f0c033ff000cf0ce3f338f30e0cfc8f00e3fc3bc0c3
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 22158955217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cd3337ccd3cc3f3000c0c30f0c00c1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc30c33f3cfc303f03bf0ec00f303
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 23438955217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef3c8c0e03cbccd0cc8cf20337f300307c3000c0c303cc0ccd
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfc03fc0ff33fcc0f0030c0cccefc380cef33b0c3
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 24718955217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320330430cd0f334f330000c0f03000cc000c1
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0cc3f330fc0030f3c8f00e3cc3bc0c3
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 398971237
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c3ccf03fcc0c0f0f03c0f33003cc0f030000c3c0300ccc03f30
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330433c13fc3000c13c304330c3cc33cff0f0fc0cff03c0303f0c
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc380f0e0f3c8f00e0cc383cfd00cc830fd0ff04ffc1033f430f2
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0fcfc330f0fc3c303f0cccc3f330cc0c33fc3bc003f030c03c3
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 398971257
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccf2f03bc32f3f4c320cc80fdc0040c1303003030c3c30f030cfd
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 398971277
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 398971297
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00c33233f7cfd33cbc0c0307c3000c0c3030300fd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 398971337
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0030cc8cfdf3f4cf20304c0cf033c3000c0c3000300fd
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 398971357
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccf2f03bcfd03f4cfd0cc8c3d030403d303003030c3c30f033c3d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 398971377
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc0e000c00e0cc8cf23038cfd03040fd303003030c3c30f033cfd
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 398971437
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00c33233f7cfd33cbc3c0307c3000c0c3030f00fd
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 398971457
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0e0cc8cfdf3f4cf20307c3cf007c3000c0c3030f00fd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 398971477
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0030ccbcfdf0c8cf203f7c3c0307c3000c0c3030f0cfd
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 398971497
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0333cbcfd0ccbc0e03f7c3c0307c3000c0c3030f0cfd
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 398971557
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00c33233f7cfd33cbc3c0307c3000c0c3030f00fd
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 398979217
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0e0cc8cfdf3f4cf2f0f40c130f7c3000c0c30f0040fd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 398987217
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b0030cc8cf230380fd33f7c3000c0c300307cfd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 1678995217
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c3ccf03fcc0c0f0f03c0f33003cc0f030000c3c0300ccc03f30
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f40cfd3cf043fc13ff04f0c103307cff0f0fc0cff00030433c1
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c30fc38ff0ef000c330e3cc383cf200cc830f23c0380f0e
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cff0f3c03c330f3cc3c0fc333f0cc3c3f330c03c3f0f0fcfc3
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 2958995217
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303ccf2f0c8332f03bcfd03f4cfdc00403030c3c300304c32
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 11918995217
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f000ccf2f03b003f3f40fd33f7c3000c0c300304332
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 14478995217
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc0e0cc8cf2c00c0fd33f7c3000c0c300307cfd
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 15758995217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc00cc3f303833233cbc0e33f40c103f7c3000c0c30f007cfd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 24718995217
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c830fd0f3f403323fcc000c1000c0f03003cc00cc1
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcff3f0c3fc3cff03f0fcfc33fc3bc003f0f0cf03f
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 399011237
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ef000c30fd00cc830f20033003cc000c0f0300003000c1
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 399011337
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f0cff0ef000c3cf200cc830f23c03830fd003040cc13fcc000303c0c00f3000f303cfd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 399011397
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf03f300c0f033f03830f23c03bc0030c3f403cc003040c30000c0f0303f0c00332
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 399011437
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fcfc3f003fc3c0f3f03c000c0f030fc0c030fc
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00300cc830f23c038f0fdfcff000c10c3f7f0fd
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 399011457
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00300cc830f23c03800c1000c0f03000ff030fd
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 399011597
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfd003040cc10c3f4ff30000c0f03003cc003fc
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f0fc3c303f0cff0e0c3c83cf23c03bc003
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 11919027217
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0303f0c0fc0033f03803cef300c30f20c3f403323f0c000303c0c00c3000304f00e
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 24719027217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320330430fd0f3f4ff30000c0f03003cc000c1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00f0fc3c3003fc03ce0f3c8f00e3fc3bc003
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 2959035217
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd0330400fd0c3f4ff30000c0f03003cc000c1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff000c03c3f0f0cf00e00cc830f20f3c8ff0e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 4239035217
noncomputable def c373tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f430fdcc3f400c1000c0f030fc0c300c1
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ccb033230ccbf032000c830323c0c80332
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c373tll c373tlr
noncomputable def c373trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0cef000f00cecc3c8f00e00338c0ce
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc3cf00f3f03cf30f3c33cf
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c373t⟩
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tll.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trl.values = true := by
  decide +kernel
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 5519035217
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cf0000fc0030003c03320c3c800c1000c0f0300c3f4f00e
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 8079035217
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fc003f0f0cf00e0c3c83cf23fc383cfd0330430fd3fcc000303c0c00f30003040332
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 9359035217
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10cf4f01f004301fc04f30fcc3c3000c0c300cc0c01
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf20cc8f32fcc803230c8cfdfcf40fdf3f7c32
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0c0c3000f0030c0ff0ef338c0effc800ef03bfce
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33f00f0f0f3c3cc3cccf
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 10639035217
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcc00c103f433000c0c30f0c0f30
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00f303030fcce0c38f0efc3bfce
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfcf0f00fcc3c3cf
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 11919035217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf03c0fcf03f000cf00e3f03bcc0300cc800c10c3f40c30000c0f0303f0c030f2
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 15759035217
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0c3c8f00ef000c30fd000c0f030003040332
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 17039035217
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c8f00efc0cb30323c0c803323c3f430fdcc3f7f030000c0f03000307f0fd
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc33ff30fffc3ffccffcc03ff00fff0cecc338f0cef000c03ff
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 20879035217
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33203cc833fd03f0430fd0fff40ff03ffc0f0f0000c0f0303cfc000c1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03fff00ffc0fff0ffcf3ce3ff38f00e0cfc83ff23c33bc003
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 22159035217
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc10cc0f3000c0c30f0c3f30
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ff7ffd0ccbcfdff040fd33f43fd
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3b003cc0ff0ef03830e3c3bcce
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff33f0f0f3c3c0ff0ff
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 23439035217
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcc00c103f433000c0c30f0c0f30
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bff2f0383f20cc8cf2f3c8ff2
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f303c30ffcef3383ce3f3b003
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ffc0ff33f03fc3ff
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 24719035217
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320330430fd0f3f4ff30000c0f03003cc000c1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0fc3f3f0fc0030f3c8f00e3fc3bc3c3
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 462883217
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f038003003833233c8c0e30c80c100c8c0100c0001f007c32
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 526883217
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccf2f03bc3200c00c130c8332
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1870883217
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0efc3bc0e0cc8cf20c380c1330433000c3030ccc3cc1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f030f0c3003f3033c0fc03c00cc030c0ff03
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 3150883217
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc03f03b003f00c33230cbc320304030000700100c8cf2
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 8270883237
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03830e0cc8cc1f304cf2f03000c303033000c3030ccc00c1
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc30ff03030c00fcc0fc030c0f003fc38003300cf03
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 8270883257
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0040c100cbc0c00c000c3030001
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f0030cc8cf2f038c03
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 8270883277
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c8c032f00c800320030700c1c00c8f00c0c033300c30030003000033000cf0033f00c
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03f300f3c03ff003f000cf0030c03f30f2f0cc830f2c0cc8f032fc0c8033230cc8f00e
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 8270883297
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc0333c80c10cc8c0c00c000cf033c0e
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 8270883337
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00f33c80c10cc8c0c00c000cf033c0e
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 8270883357
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12810e0af738000382cdee0000e08000006438200014940804e73800038200000000600000229281c0000000c806e738000382
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3811493f7b720022f48ef5000040301de00228ac077a2926c2000e000de48003d2507926e6e0002e88ef68114cca
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038286) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8a2292a4a000200018000), (unpackWindows 10 3 5 0x1edcb737cdee03bcef6dee7b9ce739c0038000), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038286) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 8270883377
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c32f0c8332f0300c100c000c3030032
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f003303bc0e000cc03
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 8270883397
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc0333c80c10cc8c0c00c000cf033c0e
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 8270883457
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0040c10ccbc3c00c003c30f0c01
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f003303bc0e000cc03
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 8270883477
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc03f03b003f00c33230cbc32f0f003000f0c3c0304cf2
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 8270883497
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00f33c80c10cc8c3c00c003cf0f3c0e
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 8270883557
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c03bc0033c00c0332000c0003c0030430f2
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 8270883577
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c300f0c00cc003f000cf0030c03800f20c3c800c1000c0003c00cc8f00e
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 8270883597
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3800333c80c10ccbc0e3cf3c3c0cf003c00c033030f3f3c
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff03c00f303c0cf030cf03fc0c303300fc03cc0f0c3
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 9550931217
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c03bc0033c00c0332000c000c10003430f2
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 9551011217
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef4e0000e08076ead0c2939ce0000e0ba7380003820001698c8040003b56201000000006000006ad31800000000c804000235699d
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ffa0003a88003da63692000e8d59a48003bb5669201da0001438076ead350e00000190e080004c643820001ab10e080038003692
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4389053924226) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b7e0023babbdf811afda01db076bf6bbdfc1dafdaff7a8d5bf0bfdebb56fc2000f68628d9bfeead0ebafffbab43ae8076811afda
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e9ab41d8ced5235684f3b54ed5a13c003da0ed530001076ac7c0768008d2b3b7f683bbabbffda0eeea3b54000100c003811ab37
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4123034423018) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4397643861666) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1076808d3b5646adab4f5685a0e0011698c0018000), (unpackWindows 12 3 5 0xefffdefcedffffd6ffbfef4076f7a7e9ce739c0038000), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4389053924226) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4123034423018) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4397643861666) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 14670899217
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200cb03233340cdc337ccd00340c1c307c3000c0c30000700d
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fcc03f00f03ff038cf2f3c8f320ccb332fccb003
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 14670907217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc83323337ccdcccb0c10337c3000c0c3003070cd
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff00c03fc0fc003c00f00ef3c800ef038c03
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 14670915217
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03ff03b003fcc8cf2f3c8c03
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 14670939217
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00043010304f3000c0c30f0c3f30
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf337f0df03430d3c340cd
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3cbc0efc3bf32f0c83323cc8cf2
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fff03f00f3033c0f0c3
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 14670947217
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc38f0e33cbccd0ccbc0e0337f300307c3000c0c303cc0ccd
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ff0c3fc0c0c300fc303cc0cc03000f003f00cf03
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 14670955217
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03803cd00cc830f20c3c000c1000c0f0303f0c030cd
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f03f3c0c303f0300fcc030000fc0033c00cfc03
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 14670979217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0040c100c0c30f0c0c3d
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00c03f30ff00333c8c0ef038c03
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14670987217
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c0c30f0c00fd
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc03303bc0ec00fc03
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14670995217
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc03f03b003f00c33233f7cfd030403030c3c3003f4cf2
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 15950883217
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc03000f003f00cc0e33c800e03040303007c010ccbc0e
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 21070883237
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcf00ef000cf003003040332000c0000c0033030f2
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 21070883277
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c0fcf00e0000fc00300cc830f2000c000cc00304000e
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 21070883337
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03830f20f3c8f00e003040cc1000c00330003300332
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc0c3f330c303f3f00fc303f000cf003f300cf303
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 21070883377
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f3c03bc0033c00c0332000c000cc0030430f2
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 21070883397
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc0303f0c0fcc033c00c0c033f00c00033c038fc0e00cc800300033000c10c3cbc003
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 21070883497
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f3c03bc0033c00c0332000c000fc0030430f2
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 21070883597
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00e3f0380332000c000fc0030430f2
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ffcf0300f0cfc033c00c0c03f300c0f03
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 22350931217
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03830f20f3c8f00e0330400cd000c00330003040332
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc0c3f330c303f3f00fc303f000cf003f300cf303
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 22351011217
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33203f04ffc1003f4f0c1000c003f000304f3c1
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ce0cc383f0e3c338f00e0c3c833f20ffc8fc0e
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c30cc0fcf030fc0cfc03f000cf003f300fc303
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc0fff0ffc0c3f33f0fc03f0c0ffcc3f
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 718891237
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3370c1033400c00c0c300304332
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 718891257
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc33403200040c100c0c3000330c1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32f0c8332cccbf32
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 718891277
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cd00c80c100c0c3000330c1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 718891297
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cccf23ccbf32f3c833203370cd030403030c000cc307332
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 718891337
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf3070c133040cd303000cc030c3000c3030f0c00c1
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3fc3b30e3c3b033f038cf2f3c8f320ccb332fcc830e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c429M : Machine 4 := unpackMachine4 718891357
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c103370cd000700100c0c3000300c1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 718891377
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3000330c1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32f0c8332cccbf32
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 718891397
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cccf23ccbf32f3c833203370cd030403030c000cc307332
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 718891437
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3370c1033403c00c0c300304332
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 718891457
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3040cdc334c0100c0c3000f00c1
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c03bc0e00cfcf23ccbf3233c800e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 718891477
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cdc3340c100c0c3000f30c1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 718891497
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 718891557
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3370c1033403c00c0c300304332
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 718891577
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80c100c0c3000f30c1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2fcc80f2c3cbcf2
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 718899217
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc33403203070c100c0c30000400d
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32f0c8332cccbf32
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 718907217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cfcf2fcc8cf2003b332c334332c30403030c00c10334f32
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1998915217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03b03333c8f32fccbcf20cc80cdc3340c100c0c30c307332
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 3278915217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd00cb03203070c100c0c3000040cd
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 4558915217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c33403230cb0c100c0c3003040cd
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0cccf2ccc8f32fccbcf2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 5838915217
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cfcf2fcc8cf2f03b332c334332c30403030c00c10334f32
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 9678915217
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032c0040c100c0c3000070c1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf2f03b0333ccbf32f0c8332ccc8cf2
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 10958915217
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c334032c0cb0c100c0c3003040cd
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 12238915217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cfcf2fcc8cf2f03b332c334332c30403030c00c10334f32
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 14798915217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03b03333c8f32fccbcf20cc80cdc3340c100c0c30c307332
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 16078915217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80c100c0c3030070c1
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff038033c0cc00efcc8cf2f3cb00e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 17358915217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0cd30cb0c100c0c3003040cd
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ec0cccf2ccc8f32fccbcf2
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 18638915217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc3300ffcf23ccbf3233cbc0e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 22478915217
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03b03333c8f32fccbcf20cc80cdc3340c100c0c30c307332
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23758915217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c334332cccb0c100c0c3003040cd
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ec0cfcf203cb0f233c8c0e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 718931257
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc30c0010cc33330c3cc33300c00c30f330000c33030fccc3c30c
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f337fccdf03343ccdcf3370cc133307c0c1c0304c0c103307ccc1
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c8f0f23cccbf3320c3cbc3320cccbf032cc0c8f03200ccb3332
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f3f33ccf30efcc3bc033ff3c8f00e0f3cb3cf23f3cbf00e
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 718931277
noncomputable def c454tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3300c0303330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c454tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0304f30cfcc3000c1f0c30330c00c33030c30c33330c
noncomputable def c454tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c454tlll c454tllr
noncomputable def c454tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccdc3337fcc130337c0cd0f3073cc1c3304ccc1f3304fcc1
noncomputable def c454tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb30323c0cbf0323f337fccdf33343ccdcf334c032
noncomputable def c454tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c454tlrl c454tlrr
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c454tll c454tlr
noncomputable def c454trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f20c3c800f2c03c8c0f2cccc8f33230ccbc3320cccbf332
noncomputable def c454trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c83cf2cf3c8fcf2c33c8ccf23c3cbf0f2033cbccf2
noncomputable def c454trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c454trll c454trlr
noncomputable def c454trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3bc30e0cc3b330e00c3b030ecc038f00efc038c30e
noncomputable def c454trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3c03ccc0f3300cfc033003cfc0f3
noncomputable def c454trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c454trrl c454trrr
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c454t⟩
theorem c454tlll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlll.values = true := by
  decide +kernel
theorem c454tllr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tllr.values = true := by
  decide +kernel
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c454tlll c454tllr (by decide +kernel) c454tlll_closed c454tllr_closed
theorem c454tlrl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlrl.values = true := by
  decide +kernel
theorem c454tlrr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlrr.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c454tlrl c454tlrr (by decide +kernel) c454tlrl_closed c454tlrr_closed
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trll.values = true := by
  decide +kernel
theorem c454trlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trlr.values = true := by
  decide +kernel
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c454trll c454trlr (by decide +kernel) c454trll_closed c454trlr_closed
theorem c454trrl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trrl.values = true := by
  decide +kernel
theorem c454trrr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trrr.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c454trrl c454trrr (by decide +kernel) c454trrl_closed c454trrr_closed
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 718931297
noncomputable def c455tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330f0cc03330cccc30330000c3303000cc0c330
noncomputable def c455tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30cf0c30330cccc33030c0c033300c00c30c30c
noncomputable def c455tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c455tlll c455tllr
noncomputable def c455tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc1f33043cc1cf3070cc10030700c103304ccc1
noncomputable def c455tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3370ccd30337c0cd03334cccd
noncomputable def c455tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c455tlrl c455tlrr
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c455tll c455tlr
noncomputable def c455trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3320cccb33323ccc8c332ff3340332c0ccbc332
noncomputable def c455trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c038fcf2ff3c83cf2cc3c8f0f2fc3cb3cf2
noncomputable def c455trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c455trll c455trlr
noncomputable def c455trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccc38f30efcc3bc30e00c3b030e30c38330e
noncomputable def c455trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf0cf3333cfc0f3003cf00f3303cc0cf3
noncomputable def c455trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c455trrl c455trrr
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c455t⟩
theorem c455tlll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlll.values = true := by
  decide +kernel
theorem c455tllr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tllr.values = true := by
  decide +kernel
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c455tlll c455tllr (by decide +kernel) c455tlll_closed c455tllr_closed
theorem c455tlrl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlrl.values = true := by
  decide +kernel
theorem c455tlrr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlrr.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c455tlrl c455tlrr (by decide +kernel) c455tlrl_closed c455tlrr_closed
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trll.values = true := by
  decide +kernel
theorem c455trlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trlr.values = true := by
  decide +kernel
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c455trll c455trlr (by decide +kernel) c455trll_closed c455trlr_closed
theorem c455trrl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trrl.values = true := by
  decide +kernel
theorem c455trrr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trrr.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c455trrl c455trrr (by decide +kernel) c455trrl_closed c455trrr_closed
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 718931337
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c33cf03ccc33f303fcc33c303f0c0f030000c33030030c33330
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccc333c30cccc33cf0cf30333c0ccffc3c00ccc030030c
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c83cf2f0f37cfcd00cc830cdf333400c1ccf333fccf03343ccd
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfcf33f03cfccf3f00cfcc333f038f30e3fc3bc333
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 718931357
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e7eeeb11271aeb1ac44ac6bac6b112acb800053c9c6a07fbac2b1a81feeb001e7ac6b11271a815eeb0ab2e0001ea0079807eeb00001ac6b07000000001809b120000602acb800050c0001eeeb072b1a815eeb0
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8d62ff77556358abddd553ce2ff77556358f758d558d638d63554f38f758d553ce2af775540038fddd4d000f8d63534003f758d4d0001dd60806b1afbbac440000000c80400063582013cd8000fc94f38e358d55
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687302872132) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ce3dd62ba8f38e358aea8d638d62baa71afbba8e2ac6bac6a388079fbba8e2ac6beeea388079eb1a8e2000f8d62648003f75899201e6000183a356000ff5d00000190e080006b04382000e000e64a71aeb1a8e2
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8d58003efee3560003bfb8d58002afeeb1a81fe676ac6a05799da71a81fe6763cd8000120eb1a807e6768d62ff76baa71a807e6768d62af76ba8f388fddaea8d623f76ba8f38abddaea3ce2ff76baa71a815e676
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429063367402) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428267179869) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0xff015e00fcff755ee8fddf775ac6bbac6358001e00280018000), (unpackWindows 9 3 5 0x56359c6a03ce3589e718d5879b00038000), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687302872132) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429063367402) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428267179869) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c459M : Machine 4 := unpackMachine4 718931437
noncomputable def c459tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f303fcc3ff30fc0c0f330000c330303c0c3f330
noncomputable def c459tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033f0ccfc0f3f0cf3c0fcf03c3c3f0f00f3c3fcf0
noncomputable def c459tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c459tlll c459tllr
noncomputable def c459tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf0033cf0cf0333ccc0f0f03ccffc0fff0fffc3f03c
noncomputable def c459tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3ff3ccc3f0f0fc0fcf33f3cfccf00f3cf3cf0ff3c
noncomputable def c459tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c459tlrl c459tlrr
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c459tll c459tlr
noncomputable def c459trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3304fffcffff000c13cff3f3fc3f3f3fcfcccff33ffc
noncomputable def c459trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f34fccdff33403cdfc3343ccd0c33730cd3c3373ccd
noncomputable def c459trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c459trll c459trlr
noncomputable def c459trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb3fcd3ff37ffcd03f37cfcdccf34f3cdfcf343fcd
noncomputable def c459trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3f03cfccf3f0fccff0e0f3c8f00e3cc3bc033
noncomputable def c459trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c459trrl c459trrr
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c459t⟩
theorem c459tlll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlll.values = true := by
  decide +kernel
theorem c459tllr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tllr.values = true := by
  decide +kernel
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c459tlll c459tllr (by decide +kernel) c459tlll_closed c459tllr_closed
theorem c459tlrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrl.values = true := by
  decide +kernel
theorem c459tlrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrr.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c459tlrl c459tlrr (by decide +kernel) c459tlrl_closed c459tlrr_closed
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trll.values = true := by
  decide +kernel
theorem c459trlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trlr.values = true := by
  decide +kernel
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c459trll c459trlr (by decide +kernel) c459trll_closed c459trlr_closed
theorem c459trrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrl.values = true := by
  decide +kernel
theorem c459trrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrr.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c459trrl c459trrr (by decide +kernel) c459trrl_closed c459trrr_closed
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 718931457
noncomputable def c460tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c460tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0ccf3333c3ccf0c33ccc0f0033cc0cf3c33c
noncomputable def c460tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c460tlll c460tllr
noncomputable def c460tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33040cc1c3304ccc1cc304f0c10030700c10c307f0c1
noncomputable def c460tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccd033370ccd33334c0cdcf304fcc1ff307c0cd
noncomputable def c460tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c460tlrl c460tlrr
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c460tll c460tlr
noncomputable def c460trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbc3320cccb333200ccb0332cf334fccdff334c332
noncomputable def c460trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecf3c8fcf2ff3cbf0f20c3cb30f23c3c83cf2
noncomputable def c460trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c460trll c460trlr
noncomputable def c460trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc38330eccc38f30ec0c38c30e3c03bf00e00c3bc30e
noncomputable def c460trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccc0f3f00cc00f3c03cfc0f3
noncomputable def c460trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c460trrl c460trrr
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c460t⟩
theorem c460tlll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlll.values = true := by
  decide +kernel
theorem c460tllr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tllr.values = true := by
  decide +kernel
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c460tlll c460tllr (by decide +kernel) c460tlll_closed c460tllr_closed
theorem c460tlrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrl.values = true := by
  decide +kernel
theorem c460tlrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrr.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c460tlrl c460tlrr (by decide +kernel) c460tlrl_closed c460tlrr_closed
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trll.values = true := by
  decide +kernel
theorem c460trlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trlr.values = true := by
  decide +kernel
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c460trll c460trlr (by decide +kernel) c460trll_closed c460trlr_closed
theorem c460trrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrl.values = true := by
  decide +kernel
theorem c460trrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrr.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c460trrl c460trrr (by decide +kernel) c460trrl_closed c460trrr_closed
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 718931477
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0033cf0cf3f330000c330303ccc3303c
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3373ccd3f337c0cd3ccf3f33c003043ccd
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cbf0f20f3cb30f2fc0c803320c3c8f0f2
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cfc033f03ccf30eff3c8f00efc03bf30e
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 718931497
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0f03cfc0f0033c3ccc3f330000c33030fc0c3303c
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd3c337f0cd0f33400c1cccf0f33cfccf3c0cd
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333cc3bc0333c0cc3cf2ff33403320c3c8f00e
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3cff0f30c3cf30f33c3cfccf3
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 718931557
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cdcccf000c103307303c000c330303ccc0033c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf33cc3bc033f03cc3cf20f33403320c3c8f00e
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 3278939217
noncomputable def c464tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0004c301cffc300013000433f0ccfc030f0000c33030cc3c03ff0
noncomputable def c464tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f013fc04cf01f3c043f01fcc040f010cc0733013cc070f01
noncomputable def c464tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c464tlll c464tllr
noncomputable def c464tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f370fcdc0f34c3cdf0f34c0cdf0337000d0030700c1c033403cd
noncomputable def c464tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc32f30cbf032030cb0c320c0cb3032f3f34c032f00c8f032
noncomputable def c464tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c464tlrl c464tlrr
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261889) c464tll c464tlr
noncomputable def c464trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc83f320cccb33323cccb033230ccbfc32cf0c8fc3200ccbc332
noncomputable def c464trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff23c038f3f2fcfc8fff2cc3c8f0f23fccbff320c3cbf0f2
noncomputable def c464trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c464trll c464trlr
noncomputable def c464trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff3bc033ff03bf0cefcf383c0ecf038cc0e0303b0c0ef3038fc0e
noncomputable def c464trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cff3f3fcf33f003fc0cf03ccf0f33c0cccc333f0ccccf33
noncomputable def c464trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c464trrl c464trrr
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c464t⟩
theorem c464tlll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlll.values = true := by
  decide +kernel
theorem c464tllr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tllr.values = true := by
  decide +kernel
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c464tlll c464tllr (by decide +kernel) c464tlll_closed c464tllr_closed
theorem c464tlrl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlrl.values = true := by
  decide +kernel
theorem c464tlrr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlrr.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c464tlrl c464tlrr (by decide +kernel) c464tlrl_closed c464tlrr_closed
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261889) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trll.values = true := by
  decide +kernel
theorem c464trlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trlr.values = true := by
  decide +kernel
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c464trll c464trlr (by decide +kernel) c464trll_closed c464trlr_closed
theorem c464trrl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trrl.values = true := by
  decide +kernel
theorem c464trrr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trrr.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c464trrl c464trrr (by decide +kernel) c464trrl_closed c464trrr_closed
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 4558939217
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc301f0c0403010ffc33ff0c0c0730f00cfc33030000c030300c3c333f0
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0304ff010fc073f01ffc070f0133c07f301ccc04f30103c07cf01
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32c00c8cfcd03f370fcdf3f3703cd30f37c0cdc0334c0cd00f37c3cd
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccbfc32cf0c8fc3200cc8cc32f30c80c323c0cbf032c30c83c32
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f23cfcb30f2ffcc830f23c3c83f32cfcc8f3320cccb3332fccc8ff32
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0e3f03bcc0ec3038cc0e0f038f00efc038000e3ffcbfff2c00380c0e
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0ccc0033c3f3bffcef00cf03cefcf3bf0ce0033b00ce00f380fce
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcff3f3c03cf0033fc0cff0f3fcf330003f0f33f0ccc0f3333ccfc00f
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 5838939217
noncomputable def c466tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c04c3010ffc33ff000c0730f00cfc33030000c030300c3c333f0
noncomputable def c466tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc07ff01f3c043f01cfc040f01c3c04f3010cc073301fcc04cf01
noncomputable def c466tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c466tlll c466tllr
noncomputable def c466tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f34cfcd30f37c3cd03f37c0cd00f3700cdc030400cd3033703cd
noncomputable def c466tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccbc332ff0c80332c0cc83c32cf0c8cc32030cb0c32f30c8fc32
noncomputable def c466tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c466tlrl c466tlrr
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c466tll c466tlr
noncomputable def c466trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c8f3f20c3cb30f23c3cb3f323fccbf332cccc8f3320fccbff32
noncomputable def c466trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f03bfc0ef30383c0ecf0380c0ec3038f00e3ffcbfff2fc038cc0e
noncomputable def c466trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c466trll c466trlr
noncomputable def c466trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccccf3330ccfc33303ccfc03300ccc0033fcf3bffcec00cf0333
noncomputable def c466trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f3fcfcfc0f3fc3cf03f3f00cff033fc00f0003f000f0033c03cf
noncomputable def c466trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c466trrl c466trrr
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c466t⟩
theorem c466tlll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlll.values = true := by
  decide +kernel
theorem c466tllr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllr.values = true := by
  decide +kernel
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c466tlll c466tllr (by decide +kernel) c466tlll_closed c466tllr_closed
theorem c466tlrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrl.values = true := by
  decide +kernel
theorem c466tlrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrr.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c466tlrl c466tlrr (by decide +kernel) c466tlrl_closed c466tlrr_closed
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trll.values = true := by
  decide +kernel
theorem c466trlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlr.values = true := by
  decide +kernel
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c466trll c466trlr (by decide +kernel) c466trll_closed c466trlr_closed
theorem c466trrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrl.values = true := by
  decide +kernel
theorem c466trrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrr.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c466trrl c466trrr (by decide +kernel) c466trrl_closed c466trrr_closed
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 9678939217
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc040f010cc04f001fc004f3010ffc033f0ccfc030f0000c33030cc3c33ff0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3200cc8cfcdf0f340fcdf3f37c0cd00f3400c13fc07ff0130334c3cd
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc0efc3383c0efc0380c0e3f038fff20c038f0f20fcc830f23cfc8f00e
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc00f33ccfcf33f033cc333f0ccfc033fff38c03300ccc0f33
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 10958939217
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff010fc04ff01fcc0433013cc040f010ffc033f0ccfc030f0000c33030cc3c33ff0
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc8f332030c8f032fc0c8033233f37c3cd03f3403cd30337c0cd30f37cfcd
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0e030383c0e3c038fff2fffcbf00e3cfc8f0f2fc3cbff320fcc8ff320c3cbf3f2
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3fcfcff003ccf33f3ccfc0cff0ccc033330ccfffcefc33bf3cef00cc0f33
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 12238939217
noncomputable def c469tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5557434d384c0f55d4d34e1303d57400d384c1555d0034e1303d57434d384c1555d000021303d574000384c15289000003000000000000c00f289000003003d574000084c1555d0000e130
noncomputable def c469tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x156110d34d3780184534d34de006110d34d3781d84434d34de0f6110d34d3781d84400d34de0f6110034d3781d84400034de156110000d3780184400d34de156110034d378
noncomputable def c469tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375334192341296) c469tllll c469tlllr
noncomputable def c469tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf55500379a295555400de68a473ca0000de25555280003789401cf00379a29000016596100400005965961d3d84534d34de156114d34d378000000003100400007965961d
noncomputable def c469tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x155580d34de450006134d3791401d80d34de451cf6034d37914f5580d34de453d56000d3791555580034de450001de59658f4000785e5963d0076000d3791400180d34de45
noncomputable def c469tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31564600893) c469tllrl c469tllrr
noncomputable def c469tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 129816681829240) c469tlll c469tllr
noncomputable def c469tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x55555e596595401cf85e596550073de596595473d5796596553d555e596595473d5596596553d5556596595555584d34de451cf6134d37914f5584d34de450073d65965955555559659655
noncomputable def c469tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x155550e1796550073d385e595401cf0e1796551cf54385e5954f5550e1796551cf54085e5954f555021796553d55617965955555585e596550073c085e5955555502179655
noncomputable def c469tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127360911644245) c469tlrll c469tlrlr
noncomputable def c469tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73d54d379a613d55534de698400004d379a610001d34de698401cf4d379a611cf5434de6984f5550d379a613d555385e595555554e1796550001c34de698555550d379a61
noncomputable def c469tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73d54d385e753d55534e179d473d50d385e753d55434e179d555550d385e751cf5400e179d4f55500385e751cf54002179d4f55500085e7555554002179d5555500385e75
noncomputable def c469tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375299832781409) c469tlrrl c469tlrrr
noncomputable def c469tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127359975396949) c469tlrl c469tlrr
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2028519874117) c469tll c469tlr
noncomputable def c469trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1cf540003293873d50034ca4e00001379a607800070de6983e0001d379a60f800070000cf120001d65963c4800004de687020000000c41c080000596107020073c00002838000779658f12
noncomputable def c469trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73d55965955a3d55565965568f5554de6985655555379a615801cf5965955a55554379a615801cf4de698561cf5534d3293873d50de698563d554379a615873d54de69856
noncomputable def c469trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127358886791758) c469trlll c469trllr
noncomputable def c469trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf5550217955a55554085e5568f55585e5955a555561796556873d50217955a55555e596556801cf85e5955a0073de596556873d57965955a3d555e596556873d585e5955a
noncomputable def c469trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1cf4d34d57a3d554002155e800074d378f6a0073c00d355e801cf0d34d57a3d555385e556955554e17955a3d554385e556955550e17955a1cf55385e556800070d378f6a
noncomputable def c469trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127358901654874) c469trlrl c469trlrr
noncomputable def c469trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375300037121370) c469trll c469trlr
noncomputable def c469trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5555534d32a1873ca000009035555400032a1955550034ca865555434d32a18f5554d38557a5555534e155e8f5550d38557a3d55400e155e955550038557a5555434e155e9555500000a86
noncomputable def c469trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf5550d331d2b5555434cc74acf55500331d2b5555400cc74ac73d50d331d2b3d554000c74ad555500031d2b3d5280000303d554a00000c0f1cf54000c74ac73d500331d2b
noncomputable def c469trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375251292653827) c469trrll c469trrlr
noncomputable def c469trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1554a4d34cc4f0076000de45acf54a0d34cc4f5552834d3313cf54a4d34cc4f555280003313cf54a0034cc4f3d55534cc74ad55554d331d2b3d5280003313d554a0034cc4f
noncomputable def c469trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf5584d37916b5556134de45ac00184d37916b0076134de45ac73d84d37916b1cf6034de45acf5580d37916b5556000de45ac00180d37916b0076034de45ad55580d37916b
noncomputable def c469trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269758309568875) c469trrrl c469trrrr
noncomputable def c469trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127359960423723) c469trrl c469trrr
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375298537837946) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375299832831605) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x4d38434e10038400214e178385e0217934de0d37800de85e59e5965965934d30d34c00d30000c0000), (unpackWindows 13 3 6 0x155583d56073d800760001855554f5551cf5401cf5552873ca0001c0000), c469t⟩
theorem c469tllll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllll.values = true := by
  decide +kernel
theorem c469tlllr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlllr.values = true := by
  decide +kernel
theorem c469tlll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375334192341296) c469tllll c469tlllr (by decide +kernel) c469tllll_closed c469tlllr_closed
theorem c469tllrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllrl.values = true := by
  decide +kernel
theorem c469tllrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllrr.values = true := by
  decide +kernel
theorem c469tllr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31564600893) c469tllrl c469tllrr (by decide +kernel) c469tllrl_closed c469tllrr_closed
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 129816681829240) c469tlll c469tllr (by decide +kernel) c469tlll_closed c469tllr_closed
theorem c469tlrll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrll.values = true := by
  decide +kernel
theorem c469tlrlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrlr.values = true := by
  decide +kernel
theorem c469tlrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127360911644245) c469tlrll c469tlrlr (by decide +kernel) c469tlrll_closed c469tlrlr_closed
theorem c469tlrrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrrl.values = true := by
  decide +kernel
theorem c469tlrrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrrr.values = true := by
  decide +kernel
theorem c469tlrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375299832781409) c469tlrrl c469tlrrr (by decide +kernel) c469tlrrl_closed c469tlrrr_closed
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127359975396949) c469tlrl c469tlrr (by decide +kernel) c469tlrl_closed c469tlrr_closed
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2028519874117) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trlll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlll.values = true := by
  decide +kernel
theorem c469trllr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trllr.values = true := by
  decide +kernel
theorem c469trll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127358886791758) c469trlll c469trllr (by decide +kernel) c469trlll_closed c469trllr_closed
theorem c469trlrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlrl.values = true := by
  decide +kernel
theorem c469trlrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlrr.values = true := by
  decide +kernel
theorem c469trlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127358901654874) c469trlrl c469trlrr (by decide +kernel) c469trlrl_closed c469trlrr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375300037121370) c469trll c469trlr (by decide +kernel) c469trll_closed c469trlr_closed
theorem c469trrll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrll.values = true := by
  decide +kernel
theorem c469trrlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrlr.values = true := by
  decide +kernel
theorem c469trrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375251292653827) c469trrll c469trrlr (by decide +kernel) c469trrll_closed c469trrlr_closed
theorem c469trrrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrrl.values = true := by
  decide +kernel
theorem c469trrrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrrr.values = true := by
  decide +kernel
theorem c469trrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269758309568875) c469trrrl c469trrrr (by decide +kernel) c469trrrl_closed c469trrrr_closed
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127359960423723) c469trrl c469trrr (by decide +kernel) c469trrl_closed c469trrr_closed
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375298537837946) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375299832831605) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 16078939217
noncomputable def c470tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x3a89e0054d5ad8432258014e26b210c89629c389ac843225b870e26b200104e0019b5a9000000000000180078c120000006000e58e80000cd9210c8960000a9aa8
noncomputable def c470tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x1b5ab8c10438f18000032425001c7800648a0c4000000000308010ea27b871356b60010862a6ad7ee800421b89ab5fba20c44600000140d
noncomputable def c470tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16477155027147480) c470tlll c470tllr
noncomputable def c470tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0xe8608a70c9844400021356bf5d0d0e8608014a98444000200cdad5c9d00003833690f1640072c0019b48754306200002952340000f356ba78a1
noncomputable def c470tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0xe864387135b4b43a1900054d6d2d0e8640a7135b4b4007422a6b66921430620014e194750c18829c38651d430623870e1947400742e26b66921
noncomputable def c470tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16352134969843985) c470tlrl c470tlrr
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 48849891393) c470tll c470tlr
noncomputable def c470trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x71e00000180e00000000610380800000b57180e02000003f5c603808007502a6ad753d831238014e1c4d60c48e29c38713583123b870e1c4d400750e26ad753d
noncomputable def c470trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x1d08336b60ae80000f35b3450860e86080066e22d80000e6d6ae4262000001b4878807800000b5d3c201e00003832450b0f80000eb5fae4262
noncomputable def c470trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 962072878610) c470trll c470trlr
noncomputable def c470trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x803369139ec0072c001923a534306200000d19bc00742e193091060e8608a9ab623f83a182e26ad88fe001d08a54c2441838f18000001203
noncomputable def c470trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x84d5aea1bcc007502a6b69ed3001d4389ada7b4c3a19029c3296c3430620a71363add0c188e1c4d8eb70e8640014aa5b0c3a190e1c3296c3
noncomputable def c470trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 75462231882305207) c470trrl c470trrr
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 127763847545530) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 147573014706942261) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 7 0x70e268a713400a9b356bf9ab5d3870e053870005387135b0a9ad9c386429c325afd71b5ab9c4d5a2a6ad066d68014a819b480019b000c90000280000600000), (unpackWindows 11 3 7 0x743210c1881d0c1001d4000e840072c00010001c7871e300000e00000), c470t⟩
theorem c470tlll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlll.values = true := by
  decide +kernel
theorem c470tllr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tllr.values = true := by
  decide +kernel
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16477155027147480) c470tlll c470tllr (by decide +kernel) c470tlll_closed c470tllr_closed
theorem c470tlrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrl.values = true := by
  decide +kernel
theorem c470tlrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrr.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16352134969843985) c470tlrl c470tlrr (by decide +kernel) c470tlrl_closed c470tlrr_closed
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 48849891393) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trll.values = true := by
  decide +kernel
theorem c470trlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trlr.values = true := by
  decide +kernel
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 962072878610) c470trll c470trlr (by decide +kernel) c470trll_closed c470trlr_closed
theorem c470trrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrl.values = true := by
  decide +kernel
theorem c470trrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrr.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 75462231882305207) c470trrl c470trrr (by decide +kernel) c470trrl_closed c470trrr_closed
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 127763847545530) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 147573014706942261) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
