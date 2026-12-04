import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3009M : Machine 4 := unpackMachine4 16398957217
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x153280003820000c48ca0400001316152aa604c5ec5ea98000281000000006000004589180000a00262a00000003281
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9a70154000120c000262c4839bd4000269c002c58950e29ce0000e08e738000382000a00014395378009546
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2633754477442) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf54caa9aa6f9bd402a8e7394e7994ea9940028000), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2633754477442) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 16399597217
noncomputable def c3010tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aaa001d85400000032810000c48ca0557780099c0000000006000004d89180000a00266a1eaa8000281
noncomputable def c3010tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aae04cd8f5eab81337b12aae04cd8f4aaa81337b1000004cd854aab80077b17aae001dec4aab81337b1
noncomputable def c3010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107352577557) c3010tll c3010tlr
noncomputable def c3010trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x99b120c0550000483bbe0000120d557800954e000a0001438002cd8950e55de0002079577800954e
noncomputable def c3010trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbbd499b2f7c055266cbdfabd499b2f7eaf500ecbd7bbd40002a9c055266caa7015403b2f5eef500ecbd7
noncomputable def c3010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2951984712359) c3010trl c3010trr
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465254937474) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99a66c9b1200240038000), (unpackWindows 11 3 5 0xf55caabbd552aaaabbd557ddeaabd402a80028000), c3010t⟩
theorem c3010tll_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tll.values = true := by
  decide +kernel
theorem c3010tlr_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tlr.values = true := by
  decide +kernel
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107352577557) c3010tll c3010tlr (by decide +kernel) c3010tll_closed c3010tlr_closed
theorem c3010trl_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010trl.values = true := by
  decide +kernel
theorem c3010trr_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010trr.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2951984712359) c3010trl c3010trr (by decide +kernel) c3010trl_closed c3010trr_closed
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465254937474) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 16399757217
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x74ca0000e0957280003820000c48ca0400001356152aae04d62c6ee980002818aae0000a040028009aa80000000060000055891809ba60000a040000003281
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc540002e9c05526acba700009ab120dd37000099f55dc000267e2ab800771655e2002555aee98007716000b562543a6e980077162aae001dc580550000483
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5956240048000), (unpackWindows 11 3 5 0x1155caabddd39ba6abc55773a6ebc5402a80028000), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 16399917217
noncomputable def c3012tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55de00024740003123281000004d58562ab8000281000000006000005589180000a0026aa00000003281
noncomputable def c3012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce620000e095728000382be620000e0af9c80008c9ce5e0002474aab81358b155f2000232739c80008c9
noncomputable def c3012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270483380509) c3012tll c3012tlr
noncomputable def c3012tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce72001df1d57c80077c7be72001df1ef9c8012cbf8aae004b2fd57c8012cbfce72004b2fc05526acba78aae001de5ef150000ba700009ab120c002d58950e55e2002555805500004832aae001de5caab8012cbf
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5956240048000), (unpackWindows 10 3 5 0x339cdf3955f3155caabaaf1bc5402a80028000), c3012t⟩
theorem c3012tll_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tll.values = true := by
  decide +kernel
theorem c3012tlr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tlr.values = true := by
  decide +kernel
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270483380509) c3012tll c3012tlr (by decide +kernel) c3012tll_closed c3012tlr_closed
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tr.values = true := by
  decide +kernel
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 17677357217
noncomputable def c3013tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15330000302000004c5854c630000302998c0000c080000003281000000006000004589180000a00262a00003123281
noncomputable def c3013tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15498b269c000262c4839b94000269d5370009546000a0001438002c58950e2aa604c5cc80550000483
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969645159170) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 10 3 5 0x1ca9955354dd37280552a66998c63180028000), c3013t⟩
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tl.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tr.values = true := by
  decide +kernel
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969645159170) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 17678157217
noncomputable def c3014tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3123281000004cd85557500119e0015499c678000000032812d540046782b5500119e0000000006000004d89180000a00266a2f5500119e0
noncomputable def c3014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb362543aaab8000302baae0000c08002800050e55ea08ceaa6aab8233aa92d6a08ceaa6b5a8233aa9bd6a08ceaa4002ce33aa9
noncomputable def c3014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24295717545) c3014tll c3014tlr
noncomputable def c3014trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55d4001b178b550006c5ead54001b17af550006c5ebd6a004553957a801154eaaae0025538b5a801154ead6a004553805aa67154e
noncomputable def c3014trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d5404cef1caac01338bbad540002f1ef550000bc7bab0000226d5750000ba70154000120c000266c483aab0000226c055266cba7
noncomputable def c3014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22857313374) c3014trl c3014trr
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733232707378) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4cd33880114cd936240048000), (unpackWindows 13 3 5 0x555755eb7ad6b5a96b5016aabaaf5556aa2d5402a80028000), c3014t⟩
theorem c3014tll_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tll.values = true := by
  decide +kernel
theorem c3014tlr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tlr.values = true := by
  decide +kernel
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24295717545) c3014tll c3014tlr (by decide +kernel) c3014tll_closed c3014tlr_closed
theorem c3014trl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014trl.values = true := by
  decide +kernel
theorem c3014trr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014trr.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22857313374) c3014trl c3014trr (by decide +kernel) c3014trl_closed c3014trr_closed
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733232707378) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 17678317217
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f03cccc03f0f338300e0c338c033cc00803f100f340cf0000c030f0003c733c2
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 2) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 17678797217
noncomputable def c3016tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33388000b256662002555400000032810000e48ca040000135715394e0000a0625380002810000000060000055c9180000a0026ac27388000281
noncomputable def c3016tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xacc812a9c76666005a71c056000048300009ab920c05626aeca7666600262a8acc81358ba9c4a0000e08002800060e000b572583b33980008da
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 717930627970) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5d57240048000), (unpackWindows 11 3 5 0x5665999e6739ce202b22539ca79c4a53940028000), c3016t⟩
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tl.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tr.values = true := by
  decide +kernel
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 717930627970) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 17678957217
noncomputable def c3017tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15338000382000004c5854e73800038299ce0000e080000003281000000006000004589180000a00262a00003123281
noncomputable def c3017tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15498b269c000262c4839bd4000269d5378009546000a0001438002c58950e2aa604c5ec80550000483
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107084112770) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 10 3 5 0x1ea9955354df37a80552a6799ce739c0028000), c3017t⟩
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tl.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tr.values = true := by
  decide +kernel
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107084112770) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 17679117217
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ef58000a1e000b361d03a2f58000a1e45de03cf0b631780f3c2dbc5e03cf0b4002800040e0000c38ca06ef580079d00000000ca0400280079a0000000006000004d871808bd6001e74000000f3615
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc5e001d73d17780075cf2a2e79e22fef189e788bf45e279e22fe31780075cf015079b2e7deba0000383000079b0e0d17880f37e28c6203cdf8af1880f37e201500000e0e3189e788bf
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724642510770) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cd9361c0038000), (unpackWindows 12 3 5 0x2a2e8bc6f18c63145df78be317ddeb8bd602a00028000), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724642510770) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 17679757217
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaaa81337b22aac001ed18002800050eb5a20000e0a2aa8000382000b36254380003123281000004cd85400280099a8000000006000004d891800000000ca055688000382
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55266caa72aac04ce2fed6b000089f8aac000227d56b000089fb4540002a9c055266fb560154000120d568800954e55ac001ed1ad6b0007b46b454001ed58000266c483
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382364703558) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1334cd936240048000), (unpackWindows 9 3 5 0x5ad655ad1558aab2ad1b45402a80028000), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382364703558) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 21516877217
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33383cd3038f0e3fc00f100c00f033c03f1
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f3c0cc333cccf3f3
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 22796877217
noncomputable def c3021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1ffc00f133c7cf000c00f033c0ff0
noncomputable def c3021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0f34fcdff34ccd3fc7ff10337ccd
noncomputable def c3021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3021tll c3021tlr
noncomputable def c3021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccfcce3c3bf0e3338fce
noncomputable def c3021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffff3fc3ff33fcfcf03f0cfcf3f
noncomputable def c3021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3021trl c3021trr
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3021t⟩
theorem c3021tll_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tll.values = true := by
  decide +kernel
theorem c3021tlr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tlr.values = true := by
  decide +kernel
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3021tll c3021tlr (by decide +kernel) c3021tll_closed c3021tlr_closed
theorem c3021trl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021trl.values = true := by
  decide +kernel
theorem c3021trr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021trr.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3021trl c3021trr (by decide +kernel) c3021trl_closed c3021trr_closed
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 24077357217
noncomputable def c3022tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231880f38d1016203ce344b1880f38d10000c38ca0405a1e6f9e00000000ca0400000f36158d28001e78231a00079e0a468001e78000280079a0000000006000004d871802c68001e78294a00079e0
noncomputable def c3022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa462005e88a3488017a222c62005e888002800040e000b361d03a3188017a22a52803ce34691a00f38d18d2803ce344b1a00f38d18d2203ce34694880f38d18c6803ce344002cdf38d1
noncomputable def c3022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824076212433) c3022tll c3022tlr
noncomputable def c3022trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb1a00eba62016879b3178b1a00f3c5ea46800031780589e6f44e8c68000317a94a0000c5e8d22001d13a318800744ea462001d13a34a0007c2e000b365e8880589e77a222c62001d13a948800744e
noncomputable def c3022trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c5003ceefe34c00075cf015079b2e7e9140000b9fa5300002e7cb4c00f37b3000079b0e0e34c0000383a5300000e0e94a0017a62a46803ae98a34a0017a6201500000e0e3140000b9f
noncomputable def c3022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412161972834) c3022trl c3022trr
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2836960213538) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x799e6f3cd9361c0038000), (unpackWindows 14 3 5 0x294a4694a46918d0b1a00b4a5231a46918c6312c6202c40028000), c3022t⟩
theorem c3022tll_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tll.values = true := by
  decide +kernel
theorem c3022tlr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tlr.values = true := by
  decide +kernel
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824076212433) c3022tll c3022tlr (by decide +kernel) c3022tll_closed c3022tlr_closed
theorem c3022trl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trl.values = true := by
  decide +kernel
theorem c3022trr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trr.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412161972834) c3022trl c3022trr (by decide +kernel) c3022trl_closed c3022trr_closed
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2836960213538) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 24077517217
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c383cd3308fc23fc00f100c00f033c03f1
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f3b0330ccf3f3
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 24077997217
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0f34cc23f080f10fc4cf000c00f03fc030d
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3f3c0ff33f0ccf3333f38033c0cf0f3
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 24078157217
noncomputable def c3025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e3c38fc20f34cc23038ff003c4cf000c00f00fc03f1
noncomputable def c3025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcfcf03fccfc0f3c3cc3333f3b033cccc3f3
noncomputable def c3025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3025tl c3025tr
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3025t⟩
theorem c3025tl_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tl.values = true := by
  decide +kernel
theorem c3025tr_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tr.values = true := by
  decide +kernel
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3025tl c3025tr (by decide +kernel) c3025tl_closed c3025tr_closed
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 24078317217
noncomputable def c3026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0308cc23f080f10fc4cf000c00f03fc03cd
noncomputable def c3026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33f3b0330ccf3f3
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3026t⟩
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  decide +kernel
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 24078797217
noncomputable def c3027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0343f13034ff000c00f033c00f1
noncomputable def c3027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cf23fcbfcdfc37ccd0f340f2
noncomputable def c3027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3027tll c3027tlr
noncomputable def c3027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcf3fc3fc33fc0fcc3fccff3f3cccf0f3c0cc0ce3338fce0ccc03f
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3027t⟩
theorem c3027tll_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tll.values = true := by
  decide +kernel
theorem c3027tlr_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tlr.values = true := by
  decide +kernel
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3027tll c3027tlr (by decide +kernel) c3027tll_closed c3027tlr_closed
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tr.values = true := by
  decide +kernel
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 24078957217
noncomputable def c3028tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdffc00f10fc7cf000c00f033c0ff0
noncomputable def c3028tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0effc8c0ef03bcf2ff340f233c8ff2
noncomputable def c3028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3028tll c3028tlr
noncomputable def c3028trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cc333ccccfce0338ccef33bfce
noncomputable def c3028trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffff3fc3ff33f00ff03f0cfcf3f
noncomputable def c3028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3028trl c3028trr
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3028t⟩
theorem c3028tll_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tll.values = true := by
  decide +kernel
theorem c3028tlr_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tlr.values = true := by
  decide +kernel
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3028tll c3028tlr (by decide +kernel) c3028tll_closed c3028tlr_closed
theorem c3028trl_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028trl.values = true := by
  decide +kernel
theorem c3028trr_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028trr.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3028trl c3028trr (by decide +kernel) c3028trl_closed c3028trr_closed
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 24079117217
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38c0e33c8ff23c380f10fc4cf000c00f03fc03cd
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfffffffcff0fff3ff03ff0ff0f30ccf333cfcf33f
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 24079597217
noncomputable def c3030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c383cd33c8ff23fc00f100c00f033c03f1
noncomputable def c3030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f3b0330ccf3f3
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3030t⟩
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tl.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tr.values = true := by
  decide +kernel
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 24079757217
noncomputable def c3031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e3338ff233c83f230380f10fc4cf000c00f03fc03cd
noncomputable def c3031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3ff0f3cfcc3333f3b033cccf03f
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3031t⟩
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  decide +kernel
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 24079917217
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383f20f34cf23fc8ff003c4cf000c00f00fc03f1
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3ff0f30fcc3333f3b033cccf3f3
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 1036893237
noncomputable def c3033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fdcff4c0e33300f100c0cf0c0330f1
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3033t⟩
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  decide +kernel
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 1037053257
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf1f33303103c7cf03030c3000c303033c0ccc
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cfffd3008c0e0ff73fdc0f40fdc3f4ffd
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 1037213257
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230383fd03f70fdcff70f1c0c40f1303003030c0cf0333303d
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1037373257
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0c40f1c3c4c0c00c0c3033c0ccc
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc023038002c3f43fdcff7002
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 1037533257
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230383fd03f70fdcff70f1c0c40f1303003030c0cf0333303d
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 1037853257
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313030ccc00c400c00c0c3033c300c
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff4c02303b0fdc3c703d03f43fd
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 1038013257
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4c0c00c0c3033c0ccc
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0230383fdc0f40fdc3f73fd
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 1038653257
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f13333cccc0c7cf03033c3000c0c3033c3c0c
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0ccffdfff4c32f3f43fd03f70fd33f73fd
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 1038813257
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7cccc0c7c31f3c0c0c00c0c3033c0ccc
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc32f0c8c0ecff4ffd03f70fd0ff7ffd
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 1038973257
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cccc0c40f1f3c0c0c00c0c3033c0ccc
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc32f0c8c0ecff4ffd03f70fd0ff7ffd
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 1039133257
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4c0c00c0c3033c0ccc
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ec0cf3fd03f70fd0ff4c32
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 1039453257
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c330cccc0c4c0c00c0c3033c00cc
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff4c32303b0fd00f703d03f43fd
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 1039613257
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc3230383fd03f70fdcff70f1c0c40f1303003030c0cf0333303d
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 2316893277
noncomputable def c3046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf033330f000c00f033c3ccc
noncomputable def c3046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cccef338033fff700e0ff73fd3ff4c0e
noncomputable def c3046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3046tl c3046tr
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3046t⟩
theorem c3046tl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tl.values = true := by
  decide +kernel
theorem c3046tr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tr.values = true := by
  decide +kernel
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3046tl c3046tr (by decide +kernel) c3046tl_closed c3046tr_closed
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 6156893277
noncomputable def c3047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf033330f000c00f033c3ccc
noncomputable def c3047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cccef338033fff700e0ff73fd3ff4c0e
noncomputable def c3047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3047tl c3047tr
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3047t⟩
theorem c3047tl_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tl.values = true := by
  decide +kernel
theorem c3047tr_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tr.values = true := by
  decide +kernel
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3047tl c3047tr (by decide +kernel) c3047tl_closed c3047tr_closed
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 12556893277
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cf00fc0cfcce00ccc33303800ec038ffd0ff73fdfff4cce
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 18956893277
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33c0fc033333bccec0cc00ec038ffd0ff73fdfff4c0e
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 21516893277
noncomputable def c3050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf033330f000c00f033c3ccc
noncomputable def c3050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fcccef338033fff700e0ff73fd3ff4c0e
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3050t⟩
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tl.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tr.values = true := by
  decide +kernel
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 22796893277
noncomputable def c3051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc4cf103c70f1f3c7cf033330f000c00f033c3ccc
noncomputable def c3051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0ffccef038cce00cfffdc03b3fdffc43fd3ff4c0e
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3051t⟩
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tl.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tr.values = true := by
  decide +kernel
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 25356893277
noncomputable def c3052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc3fc3ff03333cf00fc30f000c00f033c33f0
noncomputable def c3052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdffc43fdcff43f1cfc40f13f33fccc3c4ff1
noncomputable def c3052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3052tll c3052tlr
noncomputable def c3052trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f33f3bfce00cfcce0f3b0ce30380ce333b3ce
noncomputable def c3052trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcff3ffcc3f333cfcf3cfcc03f
noncomputable def c3052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3052trl c3052trr
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3052t⟩
theorem c3052tll_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tll.values = true := by
  decide +kernel
theorem c3052tlr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tlr.values = true := by
  decide +kernel
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3052tll c3052tlr (by decide +kernel) c3052tll_closed c3052tlr_closed
theorem c3052trl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052trl.values = true := by
  decide +kernel
theorem c3052trr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052trr.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3052trl c3052trr (by decide +kernel) c3052trl_closed c3052trr_closed
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 1036893337
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33303c4ccc3f30ff000c0cf00c303fd
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 1036893357
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3fd30380f100c0cf0333033d
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 16396893377
noncomputable def c3055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c030c3f0f0fc330f0000c0f0300c3c003f0
noncomputable def c3055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f4fff1fffc43ff1cc33000f103fc73ff1
noncomputable def c3055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3055tll c3055tlr
noncomputable def c3055trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3b300e00c3bc3fdcc3f403fd30ff4300e
noncomputable def c3055trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00f3303fcc0330cf38f3cefcf3800f3
noncomputable def c3055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c3055trl c3055trr
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3055t⟩
theorem c3055tll_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tll.values = true := by
  decide +kernel
theorem c3055tlr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tlr.values = true := by
  decide +kernel
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3055tll c3055tlr (by decide +kernel) c3055tll_closed c3055tlr_closed
theorem c3055trl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trl.values = true := by
  decide +kernel
theorem c3055trr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trr.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c3055trl c3055trr (by decide +kernel) c3055trl_closed c3055trr_closed
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 17676893377
noncomputable def c3056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd3ffc7fff10ffc400f103fc73ff10c330c3f0f0fc330f0000c030f000fc330cc
noncomputable def c3056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ffc0ff003cff3ce300cf00f30cf38c30ef0c3b300ef0ff4300e00c38f3ce
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3056t⟩
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tl.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tr.values = true := by
  decide +kernel
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 18956893377
noncomputable def c3057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd3ffc7fff10ffc400f103fc73ff10c330c3f0f0fc330f0000c030f000fc330cc
noncomputable def c3057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffcc0fcc0ff003ccc0333c0cf00f33cf3bc30e0cf38030ef0ff4300e30c3bf3ce
noncomputable def c3057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3057tl c3057tr
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3057t⟩
theorem c3057tl_closed : every (GhostNGram.checkLocal c3057M c3057S 2) c3057tl.values = true := by
  decide +kernel
theorem c3057tr_closed : every (GhostNGram.checkLocal c3057M c3057S 2) c3057tr.values = true := by
  decide +kernel
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 2) c3057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3057tl c3057tr (by decide +kernel) c3057tl_closed c3057tr_closed
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 3596893397
noncomputable def c3058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc0ec0cc0f100c0cf033303fd
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3058t⟩
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  decide +kernel
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 16396893397
noncomputable def c3059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4ccc00c0cf0f3c3ccc
noncomputable def c3059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc0e3ff7ffd303b033
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3059t⟩
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  decide +kernel
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 1036893437
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033fff4c0e0ff4cfdf3f4ffdf3f3c3c33f0cf000c3c30f3c00f1
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 1037053457
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4cfcf3f3c3133c3cf000c3030f0c3c3c
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc02303bc0e0ff4ffdf0f4cfdf3f7ffd
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 1037213457
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7cfcc0c7c31f3c3c3c00c3c3033c0cfc
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f008c0ecff4ffd33f7cfd0ff7ffd
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 1037373457
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f0f7cfcf0c40f1f3c3c3c00c3c3033c0cfc
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf002f008c0e3ff7ffdf3f43fdcff4002
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 1037533457
noncomputable def c3064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038ffd33f7cfd0ff7ffd
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3064t⟩
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tl.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tr.values = true := by
  decide +kernel
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 1037853457
noncomputable def c3065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f0f0cfcf3f3cf000c3c3033c0c3c
noncomputable def c3065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230383fdf0f4cfdf3f4ffd
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3065t⟩
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  decide +kernel
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 1038013457
noncomputable def c3066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230383fdf0f4cfdf3f4ffd
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3066t⟩
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 1038173457
noncomputable def c3067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f008c0ef038ffd33f7cfd0ff7ffd
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3067t⟩
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  decide +kernel
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 1038653457
noncomputable def c3068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038ffd33f7cfd0ff7ffd
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3068t⟩
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tl.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tr.values = true := by
  decide +kernel
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 1038813457
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038ffd33f7cfd0ff7ffd
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 1038973457
noncomputable def c3070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038ffd33f7cfd0ff7ffd
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3070t⟩
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tl.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tr.values = true := by
  decide +kernel
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 1039133457
noncomputable def c3071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c0ec0ccffd33f7cfd0ff7ffd
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3071t⟩
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tl.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tr.values = true := by
  decide +kernel
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 1039453457
noncomputable def c3072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038ffd33f7cfd0ff7ffd
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3072t⟩
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tl.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tr.values = true := by
  decide +kernel
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 1039613457
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038ffd33f7cfd0ff7ffd
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 1036893477
noncomputable def c3074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b0333ff7ffd303bcfc03c7cf000c0cf033f03fd
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3074t⟩
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  decide +kernel
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 9996893497
noncomputable def c3075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc03c7cf000c3c3033c3c3c
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303b033f0ccffd33f7cfd0ff7ffd
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3075t⟩
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 11276893497
noncomputable def c3076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0ec0cc0f100c0cf033f03fd
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  decide +kernel
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 3596893537
noncomputable def c3077tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0fc0c3f0f0fc330f0000c030300c3c003f0
noncomputable def c3077tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcfffc0303c003f33ff033fc3cff00ffc0fff0
noncomputable def c3077tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c3077tlll c3077tllr
noncomputable def c3077tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fc0cff333fc3cff0c3fccc3f003fcc0ff3c3fc
noncomputable def c3077tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13fff3fffc003c43ffcc3ff0cffcf3ff33ffc
noncomputable def c3077tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c3077tlrl c3077tlrr
noncomputable def c3077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c3077tll c3077tlr
noncomputable def c3077trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd3ffc7fff1c00f43ff1c3fc4cff1f3fc73ff1
noncomputable def c3077trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffdc3ff4cffdf3ff7c3fd00ff703fd30ff40ffd
noncomputable def c3077trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c3077trll c3077trlr
noncomputable def c3077trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fce3cf3bf3ce0ff3833ce3fff7fffd0c03b33ce
noncomputable def c3077trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3fc3cf33f3fc0cffff38c0333033cc3cf
noncomputable def c3077trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c3077trrl c3077trrr
noncomputable def c3077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c3077trl c3077trr
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3077t⟩
theorem c3077tlll_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tlll.values = true := by
  decide +kernel
theorem c3077tllr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tllr.values = true := by
  decide +kernel
theorem c3077tll_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c3077tlll c3077tllr (by decide +kernel) c3077tlll_closed c3077tllr_closed
theorem c3077tlrl_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tlrl.values = true := by
  decide +kernel
theorem c3077tlrr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tlrr.values = true := by
  decide +kernel
theorem c3077tlr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c3077tlrl c3077tlrr (by decide +kernel) c3077tlrl_closed c3077tlrr_closed
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c3077tll c3077tlr (by decide +kernel) c3077tll_closed c3077tlr_closed
theorem c3077trll_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077trll.values = true := by
  decide +kernel
theorem c3077trlr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077trlr.values = true := by
  decide +kernel
theorem c3077trl_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c3077trll c3077trlr (by decide +kernel) c3077trll_closed c3077trlr_closed
theorem c3077trrl_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077trrl.values = true := by
  decide +kernel
theorem c3077trrr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077trrr.values = true := by
  decide +kernel
theorem c3077trr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c3077trrl c3077trrr (by decide +kernel) c3077trrl_closed c3077trrr_closed
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c3077trl c3077trr (by decide +kernel) c3077trl_closed c3077trr_closed
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 16396893537
noncomputable def c3078tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc0ffc33ff03c0f330f0000c0f0300c3c00ff0
noncomputable def c3078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc3cff00ffc33ff033fc3c3f003fc30ff333fc
noncomputable def c3078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c3078tll c3078tlr
noncomputable def c3078trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fdcc3f403fd30ff7303d3fff000f103fc430fd
noncomputable def c3078trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff300ccc0ff30ffc33ce33ff73ffd0c0383fce
noncomputable def c3078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3078trl c3078trr
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3078t⟩
theorem c3078tll_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tll.values = true := by
  decide +kernel
theorem c3078tlr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tlr.values = true := by
  decide +kernel
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c3078tll c3078tlr (by decide +kernel) c3078tll_closed c3078tlr_closed
theorem c3078trl_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078trl.values = true := by
  decide +kernel
theorem c3078trr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078trr.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3078trl c3078trr (by decide +kernel) c3078trl_closed c3078trr_closed
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 1036893557
noncomputable def c3079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330ff4c0e33f003033c00f1
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3079t⟩
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  decide +kernel
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 17676893577
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec0cc0f100c0cf033f03fd
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 18956893577
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc3cec0cfc3303c43fd00c0cf033f0c0e
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 3596893597
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cc0e03f43fdc0cccfc03c4cf000c0c3030f003d
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 16396893597
noncomputable def c3083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cfc03c7c3df3c3c3c00c3c3033c0cfc
noncomputable def c3083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff303b0330ff4ffdfff4cff
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3083t⟩
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  decide +kernel
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 1037061217
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf1f3c7cf000c303033c3c31
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef03bffdf3f43fd3ff7c02
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 1037221217
noncomputable def c3085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f703100c0cf0f3c3c31
noncomputable def c3085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02303bffd0ff73fd3ff4c02
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3085t⟩
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  decide +kernel
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 1037381217
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f7c3100c0cf0f3c00f1
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038002cff4ffdfff7002
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 1037541217
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033fff43fd3ff7c0233f40f1f0f7cf000c0cf0f0c7cfd
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 1037861237
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf1f3c0c0c00c303033c3c0c
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f008c0ef038ffd33f7cfd0ff7ffd
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 1037861257
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7c0c00c7031003300c00c0cf0f3c0c0c
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cfffd300bc020ff73fdf0f4cfdf3f4ffd
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 1037861277
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c0cf0c40f133c3cf000c0c30f0c0c0c
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf002f008c0e0ff4ffd03f4cfdf3f7ffd
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 1037861297
noncomputable def c3091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc023038ffdf3f43fdfff7c3df0c40f1303003033c3cf0f030cfd
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3091t⟩
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  decide +kernel
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 1037861337
noncomputable def c3092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c0cf0c400c00c0cf0f3c0c0c
noncomputable def c3092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038ffd33f7cfd0ff7ffd
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3092t⟩
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  decide +kernel
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 1037861357
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30c7c3103c4c0c00c0cf0f3c3c0c
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230383fdf0f4cfdf3f4ffd
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 1037861377
noncomputable def c3094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d0c3f7f031003c4f03dfc3c0f00c000c030f03c3c3f00c
noncomputable def c3094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033f00cc300e3c03bf00e3cff7f3fdfc3f403fd0cff7f002
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3094t⟩
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tl.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tr.values = true := by
  decide +kernel
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 1037861437
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c3cf0c7cf000c3c3033c0c3c
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038ffd33f7cfd0ff7ffd
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 1037861457
noncomputable def c3096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc023038ffdf3f43fdfff7c3df0c40f130f003033c3cf0f0f0cfd
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3096t⟩
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  decide +kernel
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 1037861477
noncomputable def c3097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc023038ffdf3f43fdfff7c3df0c40f130f003033c3cf0f0f0cfd
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3097t⟩
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  decide +kernel
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 1037861557
noncomputable def c3098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c3c00c0cf0f3c3c3c
noncomputable def c3098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038ffd33f7cfd0ff7ffd
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3098t⟩
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  decide +kernel
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 1038021217
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c0e3ff7cfd0ff7ffdf0f40f130f7cf000c0cf0f0c4cfd
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 1038181217
noncomputable def c3100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0efff43fd3ff7c0233f40f1f0f7cf000c0cf0f0c7cfd
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3100t⟩
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  decide +kernel
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 2318341217
noncomputable def c3101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c7c3df3c3c3100c303033c00f1
noncomputable def c3101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff03b033303fc020ff4ffdfff4c0e
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3101t⟩
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  decide +kernel
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 11278341217
noncomputable def c3102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff7c3103c4cf000c00f0f3c03f1
noncomputable def c3102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc0cc00fc03fc0e333800e300bc023038033
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3102t⟩
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  decide +kernel
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 15118341217
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f7cf000c3c3033c3c31
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03330ffc020ff4ffdfff4c0e
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 24078341217
noncomputable def c3104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7ff1fcc40f1f3c4ff0ffc0cf000c00f0f3c3c31
noncomputable def c3104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf308fc2fc080c23308ffdfff7cfdfcf4cfd0ff7c02
noncomputable def c3104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3104tll c3104tlr
noncomputable def c3104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf3333f3bfcec0cc0ce3338f0e303bc0efc3bcce
noncomputable def c3104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff33f3cfff3f30ffc3fcfcc03fc0fc33f
noncomputable def c3104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3104trl c3104trr
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3104t⟩
theorem c3104tll_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tll.values = true := by
  decide +kernel
theorem c3104tlr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tlr.values = true := by
  decide +kernel
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3104tll c3104tlr (by decide +kernel) c3104tll_closed c3104tlr_closed
theorem c3104trl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104trl.values = true := by
  decide +kernel
theorem c3104trr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104trr.values = true := by
  decide +kernel
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3104trl c3104trr (by decide +kernel) c3104trl_closed c3104trr_closed
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 1038661217
noncomputable def c3105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f0c8c0e3ff7cfd0ff7ffdf0f7c3103c4cf000c3c30f3c0cfd
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3105t⟩
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  decide +kernel
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 1038821217
noncomputable def c3106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033fff43fd3ff7c3233f40f1f0f7cf000c0cf0f0c7cfd
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3106t⟩
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  decide +kernel
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 1038981217
noncomputable def c3107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033fff43fd3ff7c3233f40f1f0f7cf000c0cf0f0c7cfd
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3107t⟩
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  decide +kernel
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 1039141237
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c70f1c030ccc00c0cf0f3c3ccc
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c0ec0ccffdf3f43fdcff7ffd
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 1039141257
noncomputable def c3109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7c3103c70f13333ccc00c0cf0f3c0c31
noncomputable def c3109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc32303b033cff4ffd33f7cfd0ff7ffd
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3109t⟩
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tl.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tr.values = true := by
  decide +kernel
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
