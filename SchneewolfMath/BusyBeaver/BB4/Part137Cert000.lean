import SchneewolfMath.BusyBeaver.BB4Partition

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
