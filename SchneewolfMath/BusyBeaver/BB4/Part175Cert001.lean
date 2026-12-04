import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c116M : Machine 4 := unpackMachine4 804181597
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dc0c40f1c3c703c00c3c3000f0031
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc02f034ccdf334c3e
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 868181597
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0340f1c3c703c00c3c3000f0031
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc3ef334c0230f80f3
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 4260661217
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf1f0c003100c303030c00f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc3e000f0030008c02c334ccdf334c3e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 6308661217
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001a3aca2800030200009324c0800057093020000000ca0405b000050d0000000060005680001802d940000a040028003b35
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d5c4eb0c0006270717b29c0002a6c05b02b89ab0001849920c0004eb8483000189d70e8002d71385a0000649920cb650006717
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783026314298) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x275c02b8c4ea0056b89d70949938498c930000), (unpackWindows 4 3 5 0x16c5b280028000), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783026314298) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 7716661217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f0c003100c303030c00f1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30fbc3e003fccd03370cd3334c02
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 11492661217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x109b8c080028003a35a28a0000c0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa674274cb4500067170000e84dc5c00019294830168033a0a80004dc64830000e32520c0002529483
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d0999d084dc03392949929719337180030000), (unpackWindows 4 3 5 0x1685a280028000), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 11940661217
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4f030fc0c00031f00c03030000c30030300c33030
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000d3c3c7f0f10003430f1c03c4c0f1f03c730f1
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00b30cd3c337f0cd30337c0cdf003400cdc033430cd
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3000fc0030003c0003cc0f8f03efc0fb0003
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 12708661217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9324c080028003a35a28a0000c0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x168033a6acb4500067170000e9c1c5c0003926483000a0001a3800299d38520000649920c0004e0e483
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68981506) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xce9ba709c1c033a0e4a4c9724c64980030000), (unpackWindows 4 3 5 0x1685a280028000), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68981506) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 20516661377
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc40f1c3c73f1f030cf0f3c00f000c3c30c3c0031
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3f803ff0f8c0230f8cfe3f343cdcf34ccd03370cdf337fcd
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 20516661577
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc40f1c3c73f1f0f0cf0f3c00f000c3c30c3c0031
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f33f8c0230fbcfe3f343cdcf34ccd03370cdf337fcd
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 23204661217
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccd0c3400dc03730d03c40310cc7f3000c3c30f3c30f1
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff3033c0f03f3cf8cc230f80c23008f02c308303
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 23268661217
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccd0c3400dc03730d03c40310cc7f3000c3c30f3c30f1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff3033c0f03f3cf8cc230f80c23008f02c308303
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 23332661217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdc334ccd0c3400dc03730d03c40310cc7f3000c3c30f3c30f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33fc30cf03030c03f0c0cc3e3cfb0c23c080c2330b303
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 23524661217
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800068e00006e44c080004b91302001d68cb7440028003c35001c68cb7470a280003020170000143400044c828100011920a04b8500002810000000060005680001800000000ca040004654715
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c68da3bc0075a368ef0001197225cb8500068970001137225c0029a32a630001c89900c0ed80d1b4a03b71b46d2805c00d192a000a68cb888002da32e2200011b464e80005a32403
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 790785570) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x465c89b968d8d1b5a3234652e44dc8c6d101a3c8980030000), (unpackWindows 5 3 5 0xb8001c5c280028000), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 790785570) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 23588661217
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c00310cc4f3000c0c30f0c3f30
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c334ccd3f3730d003700d0c340cd
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e00fb03e30fb0c23008f020308cc2
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff303c00cc030c0cf03
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 23652661217
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3008ccd3f3730dc03430dc3370f10cc40f1f3c0030f0c3f3000c400d
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f3c0c303cc0c03fc00cf3e000ccc2030b0c230f8c03
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 23780661217
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340cdc33430d003700dcc340f100c433133c0030f0c3f30f3c30f1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfcf330ccf33300fcc3ec308cc23c0b3cd3f34c020308f3e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 23844661217
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c700f10c3c70031000c0f030fc0c000f1
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008f0cdfc33430cdfc3c4c00df003730cd
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c133tll c133tlr
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00fff333000ff3333f0ccc33333cccf0333fc0f803330c0fb00c23030bc0c23c0f8c333
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 24164661217
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c40031c00c4f0f0000c0f030fc3c300f1
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3334cccdcc337c0cd0c3340ccdf0c37030d30c34c00dff3c7000d00c34c0cd
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0308303ec0308300200308c0c23cf3433cdccf34fccd0f3373ccdff337f3cd
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00fcf3330cccf3333fcccf033330ccff33ecccf8f33e00ccfc333
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 24292661217
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c23030830cd0c00800c2003c700f1000c0f030c00c4c00d
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333303ccc0333c0cccc333c3f08cfc2c0f08c3c203f08303e
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fcc03f3c0fccc3f3c33ccccf333ccc3f33033cc3cf3
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffc03ffc0ffc0fffc00fc0cff33fcc3ff3000ff0cff
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 24484661217
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330c03f030cc0230fb0c3c0370f1003403100c3c3003c4ccd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 24548661217
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc30ccc300fcc3e300803ec0f80c3
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 24740661217
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc700313c3c0f330fccc3f0f00ccc0c330f0cc00330000c0f030c0cc33330
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c34c30d30037fcf1c0034030dcf3c7ccf10f3c70cf1c03c40cf1333c4fcf1
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cd3f3343ccdcf337fccd333340ccdc333430cd30337c0cdcc337cccd
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00fcc0c30030f00c3f030f333e3ccf8303efcf3430020ccfbf33e
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 24804661217
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28a28000302000a0001a3805a000050d000a000e8d400299f28d10000000ca040003de82810000000060005680001802d140000a0400059e8281
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa67d9f1c0003df6797000167d9e5c05a00cf92b0000fb3d00cb450006797000afb3ec8805880cfb4a000167bd00c0003ecf797
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765393698) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb3ecf7d8cfb3ecfb3de033c0030000), (unpackWindows 4 3 5 0x1685a280028000), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765393698) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 24868661217
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7cf000c43313cc3f3000c0c30f0c0cf0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x83cdcf34fcd03370cdc03430dcc34ccd
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfb03e30f833e3c08cc23008302cc0803e
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f030f0c3000f003300ccc3
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 25124661217
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dc3c700d303703100c3c3000c40f1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3f334c0230fb0f3
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 25188661217
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33700d33340f100c3c3000c70f1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f330fbc3e03cccf3
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 25508661217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9324c080028003a35a28a0000c0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x168033e6acb4500067970000f9c1e5c0003d26483000a0001a3800299f38520000649920c0004e0f483
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69112578) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xcf9be709c1e033e0f4a4c97a4c64980030000), (unpackWindows 4 3 5 0x1685a280028000), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69112578) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 421461537
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fccfc0ff000c3c300fc3ff0
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ffcf3f03fccff3ffc
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf33700d3fc7ff100340cd
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f8ffefff8c3e3f37fcd30c8cfe
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 421461577
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fef00cc3e3334c3203f80f1c3c4c3c00c3c3000c700d
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1061461337
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7d2712aa88df49c4aaa34a28009c1c01749c4aaa151d2712aa82e9404e24523a50138914000000006000568000180547a0000602fa50138914
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ba70fd35546e9c3f4d405d000050d547400014340028003d352e940000a063a500002812dda04e1f2237681387c8bdda04e1f200000003281
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263410809512) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x151be255be92def8956fa4002e255be9d2a38956fa405be255be98df404e14f6f7d013853d8dee9c3f4d6f7ba70fd352df404e14f6fa500098e1
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7ba7126d6514e000120d51ba7126d62dee9c49b5a37ba7126d6000a0001a3b4a88000ea6bdef8956fa74a88003d75d28a0000e0805ba7126d6
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438436576233) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789106982197) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2709c480048000), (unpackWindows 17 3 5 0x5efa8df45be951d00babdef1bdcb7baa37016fa546fa5474a2e95a5140028000), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263410809512) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438436576233) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789106982197) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1061461357
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0ccccd0c3730d30c80f1c3c4ccc00c3c3000c700d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1061461377
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10034ccc00c3c3033c0031
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc33eccf8c3233343cdcf34c3e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1061461537
noncomputable def c149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3c33f33f000c3c300fc0ff0
noncomputable def c149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc4031cff0ffcfff00f1
noncomputable def c149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c149tll c149tlr
noncomputable def c149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdffc400dc0370cd
noncomputable def c149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfeff34c3230fbcfe
noncomputable def c149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c149trl c149trr
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tll_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tll.values = true := by
  decide +kernel
theorem c149tlr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tlr.values = true := by
  decide +kernel
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c149tll c149tlr (by decide +kernel) c149tll_closed c149tlr_closed
theorem c149trl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149trl.values = true := by
  decide +kernel
theorem c149trr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149trr.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c149trl c149trr (by decide +kernel) c149trl_closed c149trr_closed
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1061461557
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330c8c3e0f340cd33373cd00340f1c3c4cfc00c3c3000c700d
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1061461577
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fef0ccc3e3334c320ff80f1c3c4cfc00c3c3000c700d
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1189461537
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3c33f33f000c3c300fc0ff0
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc4031cff0ffcfff00f1
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdffc400dc0370cd
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfeff34c3230fbcfe
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 10213461217
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33333cc32cc34ccd30fb0f1c03403100c3c3003c430d
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 11493461217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400dc03403100c3c3033c00f1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f33ef0ccc3e0f373cd30c833e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 23013461217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30fbc33cf34ccd0f34c32c0370f1003403100c3c3003c40cd
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 23077781297
noncomputable def c156tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff003fc30ff033fc303f0000c0f03000fc0c3f0
noncomputable def c156tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccccf30f3ccfcf33f0cc0033300cc3c33033cc
noncomputable def c156tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c156tlll c156tllr
noncomputable def c156tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1000c70031003c4ffcc33f303fcccff33ffcc
noncomputable def c156tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd3003400cd0c3373ff1c3fc4cff10ffc4000d
noncomputable def c156tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c156tlrl c156tlrr
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c156tll c156tlr
noncomputable def c156trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f2003cb00f23c3c8cfcdc0f340fcdc3f343032
noncomputable def c156trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff233fc83ff2cffc80ff2ccfc8f3f2fcfcb0ff2
noncomputable def c156trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c156trll c156trlr
noncomputable def c156trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03fcfff8fffe000fcf3fe0c0f833feccff83ffe
noncomputable def c156trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff03fc03ffc0fffc3ff
noncomputable def c156trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c156trrl c156trrr
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c156t⟩
theorem c156tlll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlll.values = true := by
  decide +kernel
theorem c156tllr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tllr.values = true := by
  decide +kernel
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c156tlll c156tllr (by decide +kernel) c156tlll_closed c156tllr_closed
theorem c156tlrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrl.values = true := by
  decide +kernel
theorem c156tlrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrr.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c156tlrl c156tlrr (by decide +kernel) c156tlrl_closed c156tlrr_closed
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trll.values = true := by
  decide +kernel
theorem c156trlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trlr.values = true := by
  decide +kernel
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c156trll c156trlr (by decide +kernel) c156trll_closed c156trlr_closed
theorem c156trrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrl.values = true := by
  decide +kernel
theorem c156trrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrr.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c156trrl c156trrr (by decide +kernel) c156trrl_closed c156trrr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 165781397
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330f8ccd30c8303c3c403103c40cc00c3c30c33300d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 741781397
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f1f3c00cc00c3c3033c30cc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc3e0ccf333cf34fcdc334ccd0f34c32
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 805781397
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70cc00c3c300330031
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc3e3337ccd30cbc3e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 1061781397
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x34dc000040d0000eace05400000032812e100000a05b84000028101700001035b840007714000a77567834db80001800000000060005580001802e10001dc511a69dd59e0
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17003baa8f4dc00eeaa3c20a0000e08002800058e469a0002e7810400eed55d41003bb5540081dd544d8234eace0d608d00076b946a077551351a68003c5d
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104045) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3baa03b80038000), (unpackWindows 12 3 5 0x8235a6e005c235000208d35b841708d41008200028000), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104045) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 1125781397
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1c03300031c00c7f0f0000c0f0303c3c000cc
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000dcf3c4fcf1ff3c7ccf1033c70cf1333c43cf1
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032ccf34f3cdfcf3730cd30337c0cd0c33433cd
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ccf033330ccff33e0ccfb333e3ccf80333
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 3877781497
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c40fc00c3c3033c30fc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3230fb3cd0334ccd0f37032
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 101781597
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc330f8ccd30c83c3c3c403103c40fc00c3c30c3f300d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 165781597
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c70fc00c3c3003f0031
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0cc3203370cd3334c3e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 805781597
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc3ef334c320fcf00d03c70f1c3f0030f0c00fc00c4ccd
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 550101297
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec00cc3e3334c3203f80f1c3c4c0c00c3c3000c700d
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1062101297
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10034c0c00c3c3033c0031
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f8c3233343cdcf34c3e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 7718101397
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100340f1c3c4cf1f0c0c0c00c303030c0031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc3e03fb0fef334c3203370cd3334c3e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 7718101597
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4f0f0fc3c0303cc0cc0c330000c0f03000cc3c330
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf1f33c43cf1cf3c70cf1003c700f1033c4ccf1
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3433cdccf34f3cdf033430cdc0034c00d3033730cd
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cf003fb00fe0033cf33e0c0f8333ecccfbf33e
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 5670261217
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3433103c70f133c3cf000c3c30fcc0031
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f373cd3f370cd0c3730d0334ccd
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33eccf8f3e3cc8cf230c8332ccc8c3e
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00f030f0c3330c30f
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 7718261217
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31f0cc0f0f0fc3c30330000c0f03000cc0c330
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf1f33c43cf1cf3c70cf1003c700f1033c4ccf1
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cdcc33433cdccf37c0cdc0034c00d3033430cd
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033ff33e0033f333e0c0c8303e0ccf8f33e
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 8998261297
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ddd001fec1d77403c26840028003d2d017403c26875dd000040d0001ffc1c55ddd00f09a10000000ca04ba40000281ee900000a075db8000180000000006000558000180776e001e9f005d000040d
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd3ba7fc27a7bae9ff09e903ba7fc27a74ee83f0d5d000a7fc27a5cee9ff09e903ba0fc3575ddb80186d1eeba000f5774e71fffec1039c7fffb05ce71fffec1ee9c7fffb05cee83f0d5d
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1912602305) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bae8000bfed76603fff0bb768000fe2016603fff08ba98007fc2eea6001ff09dd980fffc2d20a0000e09ddd7ff0775d775ffc1dd74e77ff0775039dffc1dd5ce77ff0775ee9dffc1dd4002800058e
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd3ba7ffe13fbae9fff84f03ba7ffe13f5dd00ff84f000a7ffe13dcee9fff84f017403fe13fb7a0000c1f776e007e0dcba4000781773ba03feffb4ee80ffbfeee90001e05dddd00ff84f
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64022903806) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013202293) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1fff01fe007c0038000), (unpackWindows 17 3 5 0x775dd3bae7740eeebba777402e9ddbf74ed39ce7380e7000eee905d200028000), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1912602305) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64022903806) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013202293) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 10406261217
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334030dc0c34c30d003c700f1000c0f030c00c4c00d
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033cccc30f30c00cf0c0f80cc300ccb033230ccb0cc3
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 10470261217
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303cd0c33403cd00334000d3003700cd003c40031c00c430f0000c0f030cc3c300f1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf3330c0cc3c330c3cc3c0cf8303e00cfb03320c0c8033230cc8c33e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 10534261217
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5294ca2016c03ba2a800065d4ca200014cb8e08002800068e0000ea5328805b000050d000a000ecd4b6500002810000000060005680001800000000ca06ca28000382
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10ea5299c0045294a67000a774656c0041dd4a670011975299c0003a9971700114cba87c00052994030001971d00c0003a994032d94001dc5c05900eea47
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702368970) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3a99a528ea532ea1dd4a65c03b80038000), (unpackWindows 4 3 5 0x16c5b280028000), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702368970) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 10726261217
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0xc9b7800002034000039590c150000000031405b78800000501b26400000140401560000080dca8bce763af828ee10001d93800cbce763af8326d3000003000000000000c00014b0000030033b84000764e0558800000501
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc1ce57b9100cf0e7639ab4cf261ce7708d00cec01d9b2172a3b00766c85a3c98739dc2368eec0001e6659b0c8e576a1b70c9b0000de4d00014000358b66c320001db3933bb000079997c9b00073b275
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1050196813287453) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0xeec9801ce7508033b0073a1560055801ce5488000500000b0ec326c00004c7b26de007395227881400001c0b0ca81ce57bd95881400001c08000c763afcbd00cece77ed6c72a3b39dfb5b1c32a1d8ebf2f6640500000702
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x33b39d8f8d7ca8ece763e35cceec1ce77e9b000147395916f0c9b1ce5767ba3bb0739dfa6c55880001ce176de200007385ccef51ce763fa00031d8f8bfbb0ca8763e2feea3bd4739d8feac9900001ce17
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 890857829146966) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 890863087052461) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x39d8c739d1ce5401ce0001c0000), (unpackWindows 21 3 6 0x32a3c00cf32a3b00cee6c32f26c28eec33bb30ca8a3c98cf26eec9b26dec326c0156b2640000c6de205588000140000), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1050196813287453) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 890857829146966) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 890863087052461) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 10790261217
noncomputable def c177tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c40031c00c400f13c3c03cf0000c0f0300c3c0fcf0
noncomputable def c177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd00334c0cd0c334030d00037000d30037030d
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c177tll c177tlr
noncomputable def c177trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf8c3320ccc8303e0c0c8033200f3703cd0cf370332
noncomputable def c177trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccf0033f00cf0333cccc30ccf80cc3c330c3cc3
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c177t⟩
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tll.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tlr.values = true := by
  decide +kernel
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trl.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trr.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 10854261217
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11938e080028003a35a28a0000e0800000032810000000060005680001802d140000a0405a000050d
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa774654cb4500077170000e8c9c5c0001d08403016803ba2a800049c74030000e3a100c0002108403
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d191dd18c9c03b90841d0871d1271c0038000), (unpackWindows 4 3 5 0x1685a280028000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 11046261217
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320c33730cd3cc34330dccc37f30df03c700f1303c70031000c0f030003c4c00d
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cfff3cc00cfcf3cfccf30f3ccfcf3c33cf303e033cfc332c0cc8c3320c0f8ccf3
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 11110261217
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000dc00c400f1c03c7f0f0000c0f0303c3c00031
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032ccf34f3cdfcf3730cd30337c0cd0c33433cd
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3cccf8f33efccf8303ec0cc8c332f0cc8333e
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033ffcf30033f3cf3333cfccf30f3ccfcf3
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 11174261217
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c73330000c0f0300ccc0f330
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3370ccd3333430cd00c37030d30c340ccd
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fb0c3e330f8303e00ccb033230cc80c3e
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033cf30f0033c330fc33ccccf30f3cf330f
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 11366261217
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcd00eea45a33403ba9140028003c2da77000010340003a3361566a8001fae7b8400002810000000ca069db80001800000000060005580001802e100000a0405c000040d
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa774678f54e9dd19e3a77003ba288b840007717ee10001dc5c002800058ed53a0002e799aa3a33675d518774753754e8003c5dc20a0000e0805c00ee8a2
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1641880909) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ba203b80038000), (unpackWindows 12 3 5 0xd53b46680cd53b80170cd53546000cee105c200028000), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1641880909) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
