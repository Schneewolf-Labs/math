import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c0M : Machine 4 := unpackMachine4 8257797207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0d0003c0000c4c32
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 10817797207
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f30c8003c00c00d3037c000000c0000c4032
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 21057797247
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c4f00c3f03000313cc0000c000000f0003f000f0c0
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032cf034330dccc37300d00cc7c3310c0343c0d
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc033000c3003cc00c30f20f0cb3c32ccccb30f2
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3f000ffc03f030ff3303cf00cc3030cc0cc0c3
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 21057797447
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cfc00c7c31f0f00fc0003c000300cfc
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0300fcc3f33cb003f034c32f0c8c03
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 21057797547
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c34ccd30340310cc430df0f0cc0f303f000003c000303f3c
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccff0c33c0c0c300fcc030c0c0033cc8cf2c00f303
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 23617797247
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0c0c8c031f00c4300d3c033f00c00000f0000c0300031
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fc3003cc00c003f3c3cbf0f2003c830f2cc3c8c003
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 23617797267
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c003fc000c3032003c8c0030c034003130034f0000000330000c030c032
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 23617797287
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc0300c4c0d0003c003030c32
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 23617797327
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc3203cb00330300310003c000030c0d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 23617797347
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f03c8003c00c00d3034c0c0003c0000c4c32
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 23617797387
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc0300c4c0d0003c003030c32
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 23617797427
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc0300c4c0d0003c0030f0c32
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 23617797527
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff2c00cc0330c80f200c43313034cf2
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 23617797547
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc3203cb00300c4c0d0003c0030f00cd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 23617797587
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ffc00c0f20fc8c033034ffc00c4c3c0003c0033f0c32
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1025797247
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf313ccc7f331000c4f0ccfc333c031f0f0330c000f03c0c000000f0000c303f00c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3300cc00f3fcfcbf0f20cfcb00330c0c8030df0c34300dffcc7c00dcc0373032
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1032197267
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc7cf31c00c7f0cc000c40f31f0f0003c0c0f0030c000000f000cc300f0cc
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3f003b33f2fcfc8c0330c0cb030df0c37300dffcc4300d00c3433f2
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1038597267
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc7f00c3c3300031f030030c00000330003c00003c0
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033003cc33f2f003b0033f00c83032f0034300d00c37f0f2
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1064197267
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5e3a50000d950015780012d9587af1d001ad94000000001ad9402af1d001ad940000050000d9502adeb001adc347adeb00009c34000ab0000dc34000ab000001000000000000100c74a7000001002adeb00009c347adeb001adc34
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x500002a2d7af1d00000d357af1d001b281500000001b28152af1d001b28155e3a500002a1d00000000022812af1d000002817af1d000002812af1d0000996801578035ad9585bd78035ad9587af1d0000996800000035b2281
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1615697978513752) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x157800000eb65bd780000deb6000050000058a5bd78035b2b755e3a5000003825bd7800000ea65bd7800132b757adeb6b5b27e10157800132b75000ab6b5b27e12adeb025b27e17adeb025b27e12adeb6b5b27e101578035b2b75
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2af16001ad6cb7af16001ad6cb000100000d6cb2af16000096cb7af16000096cb5e3b00000d6cb5e3ba00000483000b40000068b0156f035ad5ca5bd6f0012d5ca00005001ad5ca5bd6f035ad5cac74b40000068b
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23566486787530) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 734478936033) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x35ad001ad0012d0000d0000900000), (unpackWindows 12 4 5 0x7af1d2af1d5bd78015785bd6f0156f7adeb2adeb000ab5e3a50000500000), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 3) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 3) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 3) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1615697978513752) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 3) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 3) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 3) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23566486787530) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 3) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 734478936033) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1070597267
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ccc0f03c3c00033330c000000f0000c30003c0
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc70f31f3cc700313c333f0cc000c40f31
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc830320cfcb030d0c037300d00c37c30d
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf3033003ccc033000fb003ef00f83033
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 3585797287
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0f0303c0cf00fc0c300cc00003c000303cc0
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037f310034c0d0cc7331ff30031c0c4f31
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200cccf2f3c8ff203343cdcc34f0dfc34c32
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcc00f03cf0f30fcf00f
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 16385797287
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330fc0ff03c0cf3003c00003c0033033c0
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d3cc7f31303433100c703130c7331
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230cbc3233c8ccdcc34f0dfc34fcd
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfcf03fc3ff0f3ffcb03303cc3f3
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 17665797287
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc7ff31fc330003103cc403c0f0f0030c000000f000cc300f0cc
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3f00fff3f2300cc00f30c0cb3032cc034030df0c3433f2
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1032197367
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc30f03c3c03c33330c000000f0000c30003c0
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c7ff31303c73f31300c40f310fcc4ff31
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcb30320cfcbc30dcc034030d30c343032
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ccc033003ccf30ecc038330eccc3bf30e
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 2305797447
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c03f0fc0ff0003cf3003c00003c0033033c0
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f313034331ccc4f31c0c4c310ff3ffc00c7c31
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8fcdff34c32fc34ccd0c3730d3c37ccd
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f3c03f0cf03cf0f33fcbff2c0cc3f3
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 3585797447
noncomputable def c25tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3cfccf00fc0ff00cc0f3000c00003c00c3003c0
noncomputable def c25tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c37f310034c0d0cc733100c7031f0c4f31
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c25tll c25tlr
noncomputable def c25trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f0c8cf2f3c83cdff340cd3c37f0df334c32
noncomputable def c25trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf0fcf3f3c0cc0f3c3cc00f
noncomputable def c25tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c25trl c25trr
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tll.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tlr.values = true := by
  decide +kernel
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25trl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trl.values = true := by
  decide +kernel
theorem c25trr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trr.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c25trl c25trr (by decide +kernel) c25trl_closed c25trr_closed
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 6145797447
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0f0f03c0cf00fc0c300cc00003c000303cc0
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c34f31fcc4c0df0c4331fff0031c0c7331
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200cccf2f3c8ff2ff34c323c37f0df337c32
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcc00f03cf0f30fcf00f
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 8705797447
noncomputable def c27tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff003cc03f3003fc00fc0000000f000fc003fc00
noncomputable def c27tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c000f0033c03cf00fcc03c303f0c00f303fcc0
noncomputable def c27tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c27tlll c27tllr
noncomputable def c27tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf313cff0fffc000c4f0fc0ff00ffc0fff00fcfc
noncomputable def c27tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30d00c34330d3cc34fc0d3c037f00d0f037fc0d
noncomputable def c27tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c27tlrl c27tlrr
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4032) c27tll c27tlr
noncomputable def c27trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c32fcf37ffcd0c0cbf0cd0fc34ff0dffc37fccd
noncomputable def c27trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3330ccfc33333ccccc330ffc8c033f00cfcc33
noncomputable def c27trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c27trll c27trlr
noncomputable def c27trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fccc3f3f0fccccf3303cfc0f3033cfccf3
noncomputable def c27trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcff033fcccff0f3fc30ff3fcfc00ff303fcf0f
noncomputable def c27trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c27trrl c27trrr
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c27t⟩
theorem c27tlll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlll.values = true := by
  decide +kernel
theorem c27tllr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tllr.values = true := by
  decide +kernel
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c27tlll c27tllr (by decide +kernel) c27tlll_closed c27tllr_closed
theorem c27tlrl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlrl.values = true := by
  decide +kernel
theorem c27tlrr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlrr.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c27tlrl c27tlrr (by decide +kernel) c27tlrl_closed c27tlrr_closed
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4032) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trll.values = true := by
  decide +kernel
theorem c27trlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trlr.values = true := by
  decide +kernel
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c27trll c27trlr (by decide +kernel) c27trll_closed c27trlr_closed
theorem c27trrl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trrl.values = true := by
  decide +kernel
theorem c27trrr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trrr.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c27trrl c27trrr (by decide +kernel) c27trrl_closed c27trrr_closed
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 9985797447
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc3f03fc0f0f3cc00003c0033003c0
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037f31303433100c4c31f0c4f31
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c8cf2f3cbfcd3c37f0df334c32
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33c3f3c0cc0f3c3cf3f3
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 11265797447
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0fc0ff03cc00003c0033003c0
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c34331fff0031f0c4c0d
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c29tll c29tlr
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33c3f303cf0f3cfccff2fcc8cf2f0cbccdff34c323ccb033
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 12545797447
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fcfff0030fc0ff03f3c003f00ffc00cf03f0c000f0030c000000f0003c300f3c0
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc37f30d00c34f00dfc034330d03cc4fffc000c7fcfc0f3f0fcfc3cff0300d
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f333fc0ccf333f00cc3ff2300ccf0330c0cbf3cdfff37ff0d0fc34ff0dfc33433f2
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3fcfcff003ccff3f3fcfc0cff0fcc03f330fccc0f3ffccc00f3f03cc0ff3
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 15105797447
noncomputable def c31tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff00c3c0f033c03f030c03303c000000c000303cc0
noncomputable def c31tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc7c310cc7331fff003133f3cfc3ff3031
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c31tll c31tlr
noncomputable def c31trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf2f337fcd30cb30d3c37c0dc034c0d0c37f0d
noncomputable def c31trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3f3cfcf03fc0cc0f33fcbff200cf0f3
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tll.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tlr.values = true := by
  decide +kernel
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31trl.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31trr.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 16385797447
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0fc0ff03c3cf3003c00003c0033033c0
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034f31fcc4c0df0c433100c703130c7331
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbfcd30cbc323337ccdcc34f0dfc34fcd
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f3c0ff0ff03cf0f33fcbff2c0cc3f3
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 18945797447
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfcff03c3c03f03c0cf00cc00003c00f300fc0
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dfcc4c0df034331ccc7031fff0031f0c4f31
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333fcbff2c0cfc3233cbfcdfc37ccd30cbcf2
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcffcffcc3ff0ff3f3c3cc3f3c0ff0ff
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 21505797447
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc34c0df037c31fff00310cc7c3c3f03fc0f300000f000cc00f03cfc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fcc0f3c3cf3f33fcbc3233cbfcdfc37ccd30cb033
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 24065797447
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0fc0ff03cc00003c0033003c0
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c34331fff0031f0c4c0d
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c35tll c35tlr
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f303cf0f3cfcfff2f3c8ff2f0cbccdff34c3233cb033
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 25345797447
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0f0f3cfcf3003c00003c003300fc0
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df03430d3c34331fff0031f0c4c0d
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333c8ff2c0ccc32f334fcdff37c32
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffffcf03fc3ff3f333cfcf30fccff3
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 1032197467
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc4ff31fc3f00031f00c403c0f0f0030c000000f000cc300f0fc
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3fcfcbf00e300cc3032cc0c8030d0c037300df0c3433f2
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1070597467
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc033fc0cc33f200c343032fc0f80f31fc3f0003100f0000003c00030c03c3f0300d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 3585797487
noncomputable def c39tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0cfccf00fc0ff00cc0f3000c00003c00c3003c0
noncomputable def c39tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30373313cc7031fff00310cc7f31
noncomputable def c39tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c39tll c39tlr
noncomputable def c39trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc803333cbcf23fc83cdcf340cd3c37f0dc334c32
noncomputable def c39trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3fc0f033fccf0fcf3f3f0cc0f3c3cc00f
noncomputable def c39tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c39trl c39trr
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tll_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tll.values = true := by
  decide +kernel
theorem c39tlr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tlr.values = true := by
  decide +kernel
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c39tll c39tlr (by decide +kernel) c39tll_closed c39tlr_closed
theorem c39trl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39trl.values = true := by
  decide +kernel
theorem c39trr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39trr.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c39trl c39trr (by decide +kernel) c39trl_closed c39trr_closed
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 4865797487
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc7f3313c3f3f0fc000c430c000f00f000000033000f0303f03c
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff00fc00ccc033fc0cc3032fc3c8030df0034300df00c833f2
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 16385797487
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffcff03c3c33f03c0cf00cc00003c00f300fc0
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc37f313037c0d0cc7331c0c4c31f0c4f31
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbc3233cbcf23f37fcdfc34ccdf334c32
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffffc3fc3ffcff0fcf3f3f0cc0f3c3cf03f
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 3585797547
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3cfccf00fc0ff00cc0f3000c00003c00c3003c0
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc3400d3037c0dccc4f3100c70310cc7f31
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff230c8cf2f3c83cd3f34ccdfc340cdf337fcd
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf0fcf3f3c0cc0f3c3cc00f
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 16385797547
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0fc0ff03c3cf3003c00003c0033033c0
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc37f313037c0d0cc733100c703130c4f31
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8c32f0c8cf2f334fcd3c37f0d3337fcd
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfcf03fc3ff0f3ffcb03303cc3f3
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 18945797547
noncomputable def c44tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f3f0fcf0f0030fccc3f003c0c0f0030c000000f000cc300c3c0
noncomputable def c44tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc034030d3fcc7ff310c037cf310fcc70f31c00c40f3133cc73f31
noncomputable def c44tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c44tll c44tlr
noncomputable def c44trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c833f2ccf34f3cdfcf34c3cdf0f3403cd30c37c30dc0f3433cd
noncomputable def c44trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ffcc0fc00ffc03fc00f3c03ccc0333cfcbf3f23c0cc303f
noncomputable def c44tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c44trl c44trr
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c44t⟩
theorem c44tll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tll.values = true := by
  decide +kernel
theorem c44tlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlr.values = true := by
  decide +kernel
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c44tll c44tlr (by decide +kernel) c44tll_closed c44tlr_closed
theorem c44trl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trl.values = true := by
  decide +kernel
theorem c44trr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trr.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c44trl c44trr (by decide +kernel) c44trl_closed c44trr_closed
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 3585797587
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3cfccf00fc0ff00cc0f3000c00003c00c3003c0
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c3400dc034c0dccc4f3100c70310cc7f31
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc803333cbcf23fc83cdcf340cd3c37f0dc334c32
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cfcfcc00f03cf0f30fcc0cf
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 16385797587
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff0fc0ff03c3cf3003c00003c0033033c0
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c34c0df03430dccc4f31c0c4c310cc7f31
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c0cccf2f3c8ff2ff34c323337ccd3f37c32
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcfffc0ff0ffc3cc3f3cfcccff
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 4990597207
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ef0f83cd30c803e33c43f10003c0000c4c0d
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3033cccfc0cc0f333f83fe3ff8cf3
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 8833797387
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f00cc0f233cb0333037c0c00c400c0003c003030c32
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 12673797387
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c8cf2c0cc0313034c0c0003c00f030c32
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 21633797387
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc40cc3c33f0cf333cc03033f000003c000303c0c
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cff0f30ccf33300fccf23fc8f323c34c3203cb033
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 25473797387
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3034f0dff33ccc3f30031fc33fc0f033f000003c00f300ccc
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30fc3f3cfcc33f03cf033cccc3f23cc8cf23fcb0f3
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1179397487
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf0333c3ccf03c3c0c0f0f03c3f0f03f000cc00f3000f00000000c000f0003f000ff00
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc380c0e00c380cf2003c830f20f3c80c32000c8303203034003100034300d0f0343c32
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0cc0c33330ccf033000ccc033fc0cc3fce0cf38f3ce0f3383f0e0c338f0ce3f338ffce
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcff3f33ffcffcf3fc3ccfcf33cfcfff3333cccff33fcccc033330cccf33303cccf0f3
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 8833797587
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0031f3f3f3c33f0ffcf0f3cc0ff003000003c00fc0033c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcfcfcc0f3c3ccccfc0cc3f23fc8f323c34c3233cb333
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 12673797587
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3034f0dfff3f3cf3f0031f0f3fc030f3f000003c00f300f3c
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3f0f3cfcc0cf0ccc033c0cccf23cc80f23fcb333
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 21633797587
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0fc8ff23034c3233cb033
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 25473797587
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3ffc0cccf20fc83f33034ffc00c7c3c0003c0033f0c32
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 2497797247
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c400d30340cc0003c0000303cc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c0f330c8033c0cccf3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 2497797447
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30cb03333cc0310003c0003f0c0d
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 3777797207
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03333cc00f30340cd0003c0000c4c32
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 5064197207
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cd0f3403200c400d0000c00f000c0d
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cfc0cc0f303383ce00cccf3
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 5067397207
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c0d00c80310000c00f00000d
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf30fcf03303383ce00cc0f3
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 5070597207
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe303403230c80310000c00f00000d
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c0f30f38033c0cccf3
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 5076997207
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80313034f0dfc03cc00003c000c03fc0
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf33303383cec0cf0f3
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 5096197207
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03fb03333ccc0d0003c0000c4c32
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 5099397207
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef034c32f0cb0310003c0000c4c0d
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3c3fb03333cc3cf
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 5102597207
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffb0fe0ffb03e30c803e03f8c0d003700d00c40003003c00c0c7032
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccfcfcccf30fcc0f3c0ccc33c3ccff3
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 5112197207
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3200f83cd30340cd00c80f10fc7c000000c0000c400d
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33cc3f3003c033c0cc3fe03f8cfe3ff80f3
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 8897797207
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dff000313037f000003c000c03cc0
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f33ccb033cccccf3
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 10177797247
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc7331f333fcc0003c00f030031
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c37f0dc33430dc034c0df03730d
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3ffc803333cbcf23fcb033
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c00fcfccff3ffcc0cf
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 10177797447
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100c4c31f0c7cfc0003c00f0f3ffc
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fc37ccdff3430dfcc4c0df034f0d
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cfff233cbcf23fcb033
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f00fcfccff3ffcf0cf
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 11457797207
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf03cc332c0cccf30c340313034cc00003c003f00c32
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 15297797247
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cdcf3700dc0c400d3034ccc3f33c000000c003030031
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3fcc03f03fccf30fcc0f300cf033c3cf3f3
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 15297797447
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff0340313034cfc0003c00f3f0c32
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 16577797207
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33370310003c0000c4c31
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf3f0cb03333cf03f
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 17864197207
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fcecf34c32303b00d30340310003c00c0c70cd
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcff300fc0ff33cc3f3c0cc0f3c3cf3f3
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 17867397207
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33b0ce003803230cb00ec0370310037c000000c0000c4c0d
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff3f333cc3f33fcf03303ccfce0f3b3ce00cf0f3
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 17870597207
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0cccf3c0fcc0d30c80310003c00c0c4cce
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 17896197207
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff33fbc0d30c80310003c003037cfe
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 17899397207
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f3fb033f3cfc3e30cbc323034000f000031f034cfe
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 17902597207
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf3c0cccf3f0fccfe30cbc323034000f000031f037cfe
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 17912197207
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33cccfec0cc03f30c80cd0f340310003c003034c3e
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 21697797247
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc3f33cccff03c0c0f303c0cf000c00003c00c300fc0
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc34f0d3037c0d0c34f31fcc433100c7031ccc700d
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f33fcbff200ccc3233c83cd03370cdcf37cf2
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fc3ffcffcff3ffcc3f333cfcf3cfcc03f
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 21697797447
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0f0f3cfcf3003c00003c003300fc0
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0cc4c0dfff0031f0c7c0d
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03303cf0f3f0c8cf23f37fcd30c8ff2
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffffcf03f0fcf3f33fcf0ff
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 21697797547
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303430dfff00310cc4fc0f0f0cc00003c000f03cfc
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0fcf03fc3ff03303cccf23f34c323fc8cf3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 22984197207
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f10003c0000c70f1
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3f37fcd30c83cd3037c0dc3373cd
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0f333cfcf300cf033f338fceff380f3
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0ff3fcfff300ff0ff
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 22987397207
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0373f13fc7ff100c70310000c00f0003f1
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3f37fcdf0343cdcf34032
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cc033c0cc0f3cf38fce333bcce0f3bfce
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffffcc0ff0fcf3f33fcf0ff
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 23016197207
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8fcdff37ccd3037c0d0f34ff1f3c43f1f0c4000f00003133c7ff1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ff33cfffec0cfcfef0f8cfe3ffbcf3
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 23019397207
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8fcdf0343cdff34ff1ffc40310003c000fc4c0d
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcfff03333ccffe33fbcfefffbcf3
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 24257797227
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0343032c00c7f3cc000c4300dccf33c0cc0cf33000c00000f00030330f3cc
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffc30f3cc3cf03fffffcb3ff23ffcbcff2c3fc8cff20ffc8c033
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 24257797247
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb303230334300dcc037c0cd000c4f3ccfcf33300c00000f0000cf30c031
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fff0fff003f0c3cf30f300ffcfff2fffc83ff2f03c80ff2cffc8c033
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 24257797327
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034ccc3f30031f303fc00003c00fc0030c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf3cfccff3c0cf33330c8f320fcb0f3
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 24257797347
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff03cc3f2c0cccf30c340313034ccc0003c003f30c32
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 24257797387
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0d3330fcc00c7fc03033f000003c00f300f0c
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc3ffcfccff300ff333c3cc3f23cc80f2c0cccf3
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 24257797527
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fcb03333cccf20cc4c0d30c83f2
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
