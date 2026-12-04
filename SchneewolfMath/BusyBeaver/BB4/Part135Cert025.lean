import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3009M : Machine 4 := unpackMachine4 7742707437
noncomputable def c3009tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bf439904f6a0001230f54b5fa48c000e000e64000035fa18000000000602a948000180ed520000600f54800048c
noncomputable def c3009tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d52ffb7af0f54806debced5201b7af0003b5ffab401ead7c16913dab5f05a4aa7a000ead2a9eb5ffab4
noncomputable def c3009tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56560540) c3009tlll c3009tllr
noncomputable def c3009tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ff6bff00f55fdaffc0ed57f6bff0000b8daffc0aa5636bff00f558daffc0ed5636bff02a95fdaffc0
noncomputable def c3009tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea36bd3f0f54b5f05f4ed52d7c17d2a948daffe801eafd0d3300038073ae4000fa1ceb92a94fdaffe8
noncomputable def c3009tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883356876) c3009tlrl c3009tlrr
noncomputable def c3009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4077198958268) c3009tll c3009tlr
noncomputable def c3009trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13da80036a50001a1cf274f5480036a5ed52000da940003f4320101ebf6bd3f13dafdaf4fc0000000c8040000073c9d
noncomputable def c3009trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a190e0800035ff6dd00000190e0807ab5ff6aded52d7fda94f54b5ff6aded52d7fdab53dab5ff6ad
noncomputable def c3009trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053531567781) c3009trll c3009trlr
noncomputable def c3009trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa7affb5f5aa9e806d7d6000effb5f5807abfed7a6000039e4e0807a806d7a64f6a01b5e993dabfed7a6
noncomputable def c3009trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed53f6be1dfb548daf8773d53f6be1dea9efdaf857000e36be15ea9e8daf857000ff6be15cf548daf877
noncomputable def c3009trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 131792159) c3009trrl c3009trrr
noncomputable def c3009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67031938) c3009trl c3009trr
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1364337554684) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7fdafd687300e7f6bc6d7bfed00dafd0c0018000), (unpackWindows 7 3 5 0x154f53da80f5ed527aa40038000), c3009t⟩
theorem c3009tlll_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tlll.values = true := by
  decide +kernel
theorem c3009tllr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tllr.values = true := by
  decide +kernel
theorem c3009tll_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56560540) c3009tlll c3009tllr (by decide +kernel) c3009tlll_closed c3009tllr_closed
theorem c3009tlrl_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tlrl.values = true := by
  decide +kernel
theorem c3009tlrr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tlrr.values = true := by
  decide +kernel
theorem c3009tlr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883356876) c3009tlrl c3009tlrr (by decide +kernel) c3009tlrl_closed c3009tlrr_closed
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4077198958268) c3009tll c3009tlr (by decide +kernel) c3009tll_closed c3009tlr_closed
theorem c3009trll_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009trll.values = true := by
  decide +kernel
theorem c3009trlr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009trlr.values = true := by
  decide +kernel
theorem c3009trl_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053531567781) c3009trll c3009trlr (by decide +kernel) c3009trll_closed c3009trlr_closed
theorem c3009trrl_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009trrl.values = true := by
  decide +kernel
theorem c3009trrr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009trrr.values = true := by
  decide +kernel
theorem c3009trr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 131792159) c3009trrl c3009trrr (by decide +kernel) c3009trrl_closed c3009trrr_closed
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67031938) c3009trl c3009trr (by decide +kernel) c3009trl_closed c3009trr_closed
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1364337554684) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 14142707437
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c3f433fc3cff3f3fcfc0f0f0fc000c3f0300c3c3f0fc
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cff8f3fe00ff4033203fcbf3fe
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 16702707437
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd0cff000c13c3f7f03c000c3f0300c3c0f0fc
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3fe00cc80ff20cffbf3fe
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 20542707437
noncomputable def c3012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffff03ffc3fff3f3fc0cff0f3fc03ff0f0fc0ffc3f03c0cfc00030fc0c030f003fc3f0fc
noncomputable def c3012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80fff03cc80ffd00ccbf0fd03f04f0fd00ff40ff2
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3012t⟩
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tl.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tr.values = true := by
  decide +kernel
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 21822707437
noncomputable def c3013tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cf601af2d333d806bcb49ef2b6be6b27bc80039ac4ef2b6be6b269d806bcb4000eb6de243799800048c000e000e24333480001800000000060269480001803cd200012313bc80039ac
noncomputable def c3013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cd2f5b77700000003201000edbc6750003adaf9d4000e01c6750f348d6dddc01e6000d310079bd6ddbcde66f5b76f00798d6ddbc3cf6d7af2d333db5ebcb4de6635b76f0079adb74c4
noncomputable def c3013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653675240628) c3013tll c3013tlr
noncomputable def c3013trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x178d4e08079806b6a60000d7d4e0800000643820000db90e080000e3538201e6b6bd7b779980035a53cd2b6bd7b400036f1a9d0000b6bea740000071a9d3cd2000d697799adaf5ed
noncomputable def c3013trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cf6f5b5f9f33dbd6d7e7ccf635b5f9e69d8d6d7e73cf635b5f9e69dbd6d7e7000e35b5f3e7bcb5eb6ce0000f5b6e7c003b5eb6ce4ef201adb3a7bc806b6ce4ef2d7adb38003bd6d7cf
noncomputable def c3013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32671446694) c3013trl c3013trr
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47936001) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16dbb6f100e2b6bdeb68d6d6bd601ac0018000), (unpackWindows 10 3 5 0x333d9e7b9a773de53bcef3301e679a40038000), c3013t⟩
theorem c3013tll_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tll.values = true := by
  decide +kernel
theorem c3013tlr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tlr.values = true := by
  decide +kernel
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653675240628) c3013tll c3013tlr (by decide +kernel) c3013tll_closed c3013tlr_closed
theorem c3013trl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trl.values = true := by
  decide +kernel
theorem c3013trr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trr.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32671446694) c3013trl c3013trr (by decide +kernel) c3013trl_closed c3013trr_closed
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47936001) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 7694707457
noncomputable def c3014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f4ffc0307c3d33c0ff000c0c303cc0cfc
noncomputable def c3014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0fc8cce0ff7ffd0cc8fce
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3014t⟩
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tl.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tr.values = true := by
  decide +kernel
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 10254707457
noncomputable def c3015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3d3ff00c133f4ff0ffc0cf000c3c30f3c0cfc
noncomputable def c3015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf3f3b00fc33c3f23338332fff4c323cc83ce
noncomputable def c3015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3015tl c3015tr
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3015t⟩
theorem c3015tl_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tl.values = true := by
  decide +kernel
theorem c3015tr_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tr.values = true := by
  decide +kernel
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3015tl c3015tr (by decide +kernel) c3015tl_closed c3015tr_closed
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 20494707457
noncomputable def c3016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c1f0f4cfc00c0cf03fc0ffc
noncomputable def c3016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcccefff43320fc8fce
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3016t⟩
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tl.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tr.values = true := by
  decide +kernel
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 1310707457
noncomputable def c3017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c133f0ffc03043f000c00f033c0ff0
noncomputable def c3017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38332f3f43fdfff43f2
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3017t⟩
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  decide +kernel
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 2590707457
noncomputable def c3018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f383320ff7ffd0fcbc3d03043c133f003033c0ff03ff3cfd
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3018t⟩
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  decide +kernel
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 3870707457
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f4ffcf0040c13fc0c3c00c0c3033c0cfc
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc0e3338fce0cc80f20ff7ffd00c83f2
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 7710707457
noncomputable def c3020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f383320ff7ffd0fcbf3d0307c3d33f003033c0ff03ff3cfd
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3020t⟩
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  decide +kernel
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 8990707457
noncomputable def c3021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc00040c133c0ff000c0c303cc0cfc
noncomputable def c3021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3f23338fcefff403203f7cfd0ff4332
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3021t⟩
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tl.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tr.values = true := by
  decide +kernel
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 10270707457
noncomputable def c3022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ffc0307c3d33c0ff000c0c303cc0cfc
noncomputable def c3022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0fc8cce3f38032f3f43fdfff4332
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3022t⟩
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tl.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tr.values = true := by
  decide +kernel
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 14110707457
noncomputable def c3023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fce0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3023t⟩
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  decide +kernel
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 16670707457
noncomputable def c3024tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1fc3f033fcfc007f03c000c3f0300c3c0f0fc
noncomputable def c3024tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f200cc8f0f2fc3c8f0323c3f7f0fd00ff7f032
noncomputable def c3024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c3024tll c3024tlr
noncomputable def c3024trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cefc33833ce3cf3bf00efcfc80ff23c038f0ce
noncomputable def c3024trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33f3c0fff03f0ccfff33f
noncomputable def c3024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3024trl c3024trr
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3024t⟩
theorem c3024tll_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tll.values = true := by
  decide +kernel
theorem c3024tlr_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tlr.values = true := by
  decide +kernel
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c3024tll c3024tlr (by decide +kernel) c3024tll_closed c3024tlr_closed
theorem c3024trl_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024trl.values = true := by
  decide +kernel
theorem c3024trr_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024trr.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3024trl c3024trr (by decide +kernel) c3024trl_closed c3024trr_closed
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 20510707457
noncomputable def c3025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3ff00c10f04ff000c00f033c0cfc
noncomputable def c3025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f38332f3f43fdfff43f2
noncomputable def c3025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3025tl c3025tr
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3025t⟩
theorem c3025tl_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tl.values = true := by
  decide +kernel
theorem c3025tr_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tr.values = true := by
  decide +kernel
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3025tl c3025tr (by decide +kernel) c3025tl_closed c3025tr_closed
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 21790707457
noncomputable def c3026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccce3f383320ff7ffd0fcbf3d0307c3d33f003033c0ff03ff3cfd
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3026t⟩
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  decide +kernel
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 23070707457
noncomputable def c3027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc1f0f40c1f007f01f304f3c33f0ff000c0cf030f0ffc
noncomputable def c3027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c38cce3f380f20fcbffdf3f43fd0cc8c0e
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3027t⟩
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tl.values = true := by
  decide +kernel
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tr.values = true := by
  decide +kernel
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 20526707457
noncomputable def c3028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c1f0f4cfc00c0cf03fc0ffc
noncomputable def c3028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfefff43320fc8ffe
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3028t⟩
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tl.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tr.values = true := by
  decide +kernel
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 21806707457
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd33f0ffc00c0cf03fc00c1
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffe0cc83f233fbc3f
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 23086707457
noncomputable def c3030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c1f0f4cfc00c0cf03fc0ffc
noncomputable def c3030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfefff43320fc8ffe
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3030t⟩
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tl.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tr.values = true := by
  decide +kernel
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 2622707457
noncomputable def c3031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff83320ff7ffd0fc80fd0307c3d33f003033c0ff03ff3cfd
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3031t⟩
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  decide +kernel
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 7742707457
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4ffc0304ff000c033033c0cfc
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8332f3f43fdfff43f2
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 9022707457
noncomputable def c3033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f233f8ffefff403203f7cfd0ff4332
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3033t⟩
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tl.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tr.values = true := by
  decide +kernel
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 10302707457
noncomputable def c3034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3034t⟩
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  decide +kernel
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 14142707457
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 16702707457
noncomputable def c3036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3036t⟩
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  decide +kernel
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 20542707457
noncomputable def c3037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304ff000c0cf00fc0cfc
noncomputable def c3037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8332f3f43fdfff43f2
noncomputable def c3037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3037tl c3037tr
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3037t⟩
theorem c3037tl_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tl.values = true := by
  decide +kernel
theorem c3037tr_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tr.values = true := by
  decide +kernel
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3037tl c3037tr (by decide +kernel) c3037tl_closed c3037tr_closed
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 21822707457
noncomputable def c3038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff83320ff7ffd0fcbc3d03043c133f003033c0ff03ff3cfd
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3038t⟩
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  decide +kernel
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 23102707457
noncomputable def c3039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3039t⟩
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  decide +kernel
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 7694707477
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f433fc003040cc100cc030f0000c0f0303f0c03cf0
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333fcc0ff0c3c00cf3f33803ce00cc80ff23c33bc00f
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 10254707477
noncomputable def c3041tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc0f3f0fcfc03ff03c3c3f0f0000c3f0300c3c033f0
noncomputable def c3041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c80ffd0fff4fffd00ff433fd0fff000c13c3f4f3fd
noncomputable def c3041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c3041tll c3041tlr
noncomputable def c3041trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f38f0ce0cf38f3ce0fcc8ff320ccc8f33203cc80ff2
noncomputable def c3041trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3fc3cf03f3ccfcff033c03cf3ff3bc00f3033cc3cf
noncomputable def c3041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c3041trl c3041trr
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3041t⟩
theorem c3041tll_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tll.values = true := by
  decide +kernel
theorem c3041tlr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tlr.values = true := by
  decide +kernel
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c3041tll c3041tlr (by decide +kernel) c3041tll_closed c3041tlr_closed
theorem c3041trl_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041trl.values = true := by
  decide +kernel
theorem c3041trr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041trr.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c3041trl c3041trr (by decide +kernel) c3041trl_closed c3041trr_closed
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 20494707477
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd0030433fc0fff00fc10ffc0f3f003fc0f0f0000c030f00cfc0fff0
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffcfff00fffc03ff03ffc3ff03f38f0ce3cf380f320fff4033203fc8ffce
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 3870707477
noncomputable def c3043tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fccc0f030fccc3f030f0000c33030fc0c330f0
noncomputable def c3043tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f700c1303f7f3fc0cff333fc3cff000c1
noncomputable def c3043tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c3043tlll c3043tllr
noncomputable def c3043tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8c032f00c8c3fdfc3f403fdc0ff7c3fd
noncomputable def c3043tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c0f2c0cc8c332f0ccbc0f2
noncomputable def c3043tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3043tlrl c3043tlrr
noncomputable def c3043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3043tll c3043tlr
noncomputable def c3043trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff2c3fc8cff2f3fcbf3f20cfcb33f23cfc80ff2
noncomputable def c3043trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3bf0ce0cf3bf00e3ffcbfff23c038f0ce
noncomputable def c3043trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c3043trll c3043trlr
noncomputable def c3043trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3c330fccc3cf00ffcf38300fcc03ff00f
noncomputable def c3043trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3f3f0f3fc3fcf0f03c3f0f0f33c3c3f0f
noncomputable def c3043trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258831) c3043trrl c3043trrr
noncomputable def c3043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3043trl c3043trr
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3043t⟩
theorem c3043tlll_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tlll.values = true := by
  decide +kernel
theorem c3043tllr_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tllr.values = true := by
  decide +kernel
theorem c3043tll_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c3043tlll c3043tllr (by decide +kernel) c3043tlll_closed c3043tllr_closed
theorem c3043tlrl_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tlrl.values = true := by
  decide +kernel
theorem c3043tlrr_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tlrr.values = true := by
  decide +kernel
theorem c3043tlr_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3043tlrl c3043tlrr (by decide +kernel) c3043tlrl_closed c3043tlrr_closed
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3043tll c3043tlr (by decide +kernel) c3043tll_closed c3043tlr_closed
theorem c3043trll_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043trll.values = true := by
  decide +kernel
theorem c3043trlr_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043trlr.values = true := by
  decide +kernel
theorem c3043trl_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c3043trll c3043trlr (by decide +kernel) c3043trll_closed c3043trlr_closed
theorem c3043trrl_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043trrl.values = true := by
  decide +kernel
theorem c3043trrr_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043trrr.values = true := by
  decide +kernel
theorem c3043trr_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258831) c3043trrl c3043trrr (by decide +kernel) c3043trrl_closed c3043trrr_closed
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3043trl c3043trr (by decide +kernel) c3043trl_closed c3043trr_closed
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 2) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 8990707477
noncomputable def c3044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f0fffc03cf00c3c3f0f0ff3c3fc30fccc3f030000c030300f0c3ff30
noncomputable def c3044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f4fcfd000f40c3d003f43ffc030043cfc0f0f030fc0cff000c1
noncomputable def c3044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c3044tll c3044tlr
noncomputable def c3044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e3f03803f23fcc800f203fc8fc3200cc800323cff4fffd3c0c8f332
noncomputable def c3044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c3f0f0c03c3c0f0cc3cf3ce0ff38fcce3fc38f0ce0cf38ffce
noncomputable def c3044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c3044trl c3044trr
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3044t⟩
theorem c3044tll_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044tll.values = true := by
  decide +kernel
theorem c3044tlr_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044tlr.values = true := by
  decide +kernel
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c3044tll c3044tlr (by decide +kernel) c3044tll_closed c3044tlr_closed
theorem c3044trl_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044trl.values = true := by
  decide +kernel
theorem c3044trr_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044trr.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c3044trl c3044trr (by decide +kernel) c3044trl_closed c3044trr_closed
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 16670707477
noncomputable def c3045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f200cc8f0f200ff4f0fdfc3f7f0320cff0f0fcfc3f030f0000c3f030fc0f000c1
noncomputable def c3045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfff03f0ccfc3f3ffcf3833ce3cf3bf00efcfc80ff23c338f03f
noncomputable def c3045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3045tl c3045tr
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3045t⟩
theorem c3045tl_closed : every (GhostNGram.checkLocal c3045M c3045S 2) c3045tl.values = true := by
  decide +kernel
theorem c3045tr_closed : every (GhostNGram.checkLocal c3045M c3045S 2) c3045tr.values = true := by
  decide +kernel
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 2) c3045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3045tl c3045tr (by decide +kernel) c3045tl_closed c3045tr_closed
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 20510707477
noncomputable def c3046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc00fc00c00f033c0cfc
noncomputable def c3046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce00fcc3f3c3bf0e0fc8c0ef03bcce
noncomputable def c3046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3046tl c3046tr
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3046t⟩
theorem c3046tl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tl.values = true := by
  decide +kernel
theorem c3046tr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tr.values = true := by
  decide +kernel
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3046tl c3046tr (by decide +kernel) c3046tl_closed c3046tr_closed
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 21790707477
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffce30fff0e0fcbc0ef3383fd03040fd33f003033c0ff03ff0332
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 2606707477
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4f032f00f4f0fdfc3f433fcf000430f0000c3f030fc0f000c1
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33cf3fefcffbf00f03fc8f0fe00cc8f0f2fc3c833fe
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 7726707477
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fdfccf033fc00307f03c0ccf030f0000c3f0303c0f0f33c
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3cffbf3fefc03c0ff23c3f8f0f2fc0c80332fc3c833fe
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 9006707477
noncomputable def c3050tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c3050tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf43ffc003043c3cfcfc3fff00c0f033fc
noncomputable def c3050tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c3050tlll c3050tllr
noncomputable def c3050tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8f0323f0c8f3fd3f3f403fd3fff4ff3d3ccf43f3d3f0f4f03d030f43c3d0ccf4f0fd
noncomputable def c3050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c3050tll c3050tlr
noncomputable def c3050trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03c300f3c03c3ffe0cff8f3fe3fff83cfe3c3f80cfe003f8ff32003c80ff20c3f8fcfe
noncomputable def c3050trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3ff3cf3ff3ffccffc33cfccf3cf3fff0f0fc3cff0f3cc3cfc0fff03c330ffcc3cf0cf
noncomputable def c3050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c3050trl c3050trr
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3050t⟩
theorem c3050tlll_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tlll.values = true := by
  decide +kernel
theorem c3050tllr_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tllr.values = true := by
  decide +kernel
theorem c3050tll_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c3050tlll c3050tllr (by decide +kernel) c3050tlll_closed c3050tllr_closed
theorem c3050tlr_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tlr.values = true := by
  decide +kernel
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c3050tll c3050tlr (by decide +kernel) c3050tll_closed c3050tlr_closed
theorem c3050trl_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050trl.values = true := by
  decide +kernel
theorem c3050trr_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050trr.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c3050trl c3050trr (by decide +kernel) c3050trl_closed c3050trr_closed
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 14126707477
noncomputable def c3051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd00304f0fdfc3f7f03c000c3f0300c3c033fc
noncomputable def c3051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffcffbf03f3c3fc33fe00cc80ff23c3f8f3fe
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3051t⟩
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051tl.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051tr.values = true := by
  decide +kernel
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 21806707477
noncomputable def c3052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc80ff20fff4f3fd03ff4fffd00ff400c13c3f433fc000c030f00fff033fd
noncomputable def c3052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3c3fcfffefc0fc0ffe0cff8f3fe0fffbf0ff
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3052t⟩
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052tl.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052tr.values = true := by
  decide +kernel
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 23086707477
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f00cc80ff23c3f800c1000c030f00cff003fd
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 2622707477
noncomputable def c3054tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1f00f433fc3cff3f3fcfc0f0f0fc000c3f0300c3c3f0fc
noncomputable def c3054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cbf03200cc8f0f200ff4c3fdf03f4f0fdfc3f7c3fd
noncomputable def c3054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3054tll c3054tlr
noncomputable def c3054trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf03e3c3fbf0fe0ffc8fff23cfcbf3f203fcbfff2
noncomputable def c3054trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffcff8f0cffc33ff3cf
noncomputable def c3054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c3054trl c3054trr
noncomputable def c3054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3054tl c3054tr
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3054t⟩
theorem c3054tll_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tll.values = true := by
  decide +kernel
theorem c3054tlr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tlr.values = true := by
  decide +kernel
theorem c3054tl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3054tll c3054tlr (by decide +kernel) c3054tll_closed c3054tlr_closed
theorem c3054trl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trl.values = true := by
  decide +kernel
theorem c3054trr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trr.values = true := by
  decide +kernel
theorem c3054tr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c3054trl c3054trr (by decide +kernel) c3054trl_closed c3054trr_closed
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3054tl c3054tr (by decide +kernel) c3054tl_closed c3054tr_closed
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 7742707477
noncomputable def c3055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fcffcf0f0fc0fcf3f33c03cf0ff3c0ccf03cf0fc0f00f30000c3f0300c3c0f33c
noncomputable def c3055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2fc0c80332fc3f40cc13c3f403fdffff03ffc3fff0f3fcff3f033fcfcff000c1
noncomputable def c3055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c3055tll c3055tlr
noncomputable def c3055trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcfefc3f8fcfeffcfbfff2fc0f8f0fe0ffcbf3f203fc833f23f3cbfcf23cfc8fff2
noncomputable def c3055trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcffcf3c33cf3cf3c0fcf3f33cf0cffc33cfffe3cffbf3feffffbfccf
noncomputable def c3055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3055trl c3055trr
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c3055t⟩
theorem c3055tll_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tll.values = true := by
  decide +kernel
theorem c3055tlr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tlr.values = true := by
  decide +kernel
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c3055tll c3055tlr (by decide +kernel) c3055tll_closed c3055tlr_closed
theorem c3055trl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trl.values = true := by
  decide +kernel
theorem c3055trr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trr.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3055trl c3055trr (by decide +kernel) c3055trl_closed c3055trr_closed
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 14142707477
noncomputable def c3056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33200ff7f0323c3f7f3fc00307f0fd0cff0f0fcfc3f030f0000c3f030fc0f0f3fc
noncomputable def c3056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fcf3fefcffbf0fefc0f8f0fe0cffbf0ff
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3056t⟩
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tl.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tr.values = true := by
  decide +kernel
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 16702707477
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe0ff4ffc0304ff000c0cf033f0332
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 20542707477
noncomputable def c3058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c3058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8cff0fffcfe0fcbc3e33f8ffe
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3058t⟩
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tl.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tr.values = true := by
  decide +kernel
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 21822707477
noncomputable def c3059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe0ff4ffc0304ff000c0cf033f0332
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3059t⟩
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  decide +kernel
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 1537907497
noncomputable def c3060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccbc3fd00ccb03fdc030403fd30ff7f3fcccff0f3fcf00f000300c3c330f00cff000c1
noncomputable def c3060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc00cf0cfc000ffff20000cc003cffcbcff20ffcb0ff2f0cc80ff233fc8fff2
noncomputable def c3060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c3060tl c3060tr
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3060t⟩
theorem c3060tl_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tl.values = true := by
  decide +kernel
theorem c3060tr_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tr.values = true := by
  decide +kernel
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c3060tl c3060tr (by decide +kernel) c3060tl_closed c3060tr_closed
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 1665907497
noncomputable def c3061t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33c033203fcb30030cff000c1000c030f0f00f003fd
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c3061t⟩
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 2) c3061t.values = true := by
  decide +kernel
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 2177907497
noncomputable def c3062t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0ccf0cf03fcb30333c0cc00c100ff7c03c000c030f00cff00332
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3062t⟩
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062t.values = true := by
  decide +kernel
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 2497907497
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff7c3fdc0307f3fc0030403fd0cff3003cf00f330f0000c030f0000f333fc
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cfc033f30330033fc0cffffcbcff23ffc80ff2c0ccbc332c3fc83033
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 2817907497
noncomputable def c3064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff4033200ff700c1f00f703fdfcff033fcccff330f0000c030f0fc0f000c1
noncomputable def c3064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cff000c0003c000ff0033ffcb0ff2f3fcbf0f2f0cc8f0f203fcbfff2
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3064t⟩
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tl.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tr.values = true := by
  decide +kernel
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 2945907497
noncomputable def c3065t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00cf0cffc3c803323c3c80ff2f00f433fc00304f03c000c030f0fc0f003fd
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3065t⟩
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 2) c3065t.values = true := by
  decide +kernel
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 3457907497
noncomputable def c3066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0333c33ff0f200cc8f0f203fc800c1f00f7f03c000c030f00cff003fd
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3066t⟩
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 2) c3066t.values = true := by
  decide +kernel
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 3777907497
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cf03fc8f0f2fc3cbf03300ff400c1f00f7f03c000c030f00cff00332
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 2) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 3845107497
noncomputable def c3068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff3f3fc0cff0c3fcf0ff333fc00ff0f0f0fc3c030f0000c30030cc3c303fc
noncomputable def c3068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc8f3fd0cff733fdfcff703fd30ff7c0c1c0304c0c100ff7c3fd
noncomputable def c3068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3068tll c3068tlr
noncomputable def c3068trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff2fffc83ff233fcbcff2cffcbf33203fcb3332f0cc833323cccb0ff2
noncomputable def c3068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c30cf3ff3bffcecc33fcfce0ff3b0fcef00380fce33f3b3fce
noncomputable def c3068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c3068trl c3068trr
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3068t⟩
theorem c3068tll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tll.values = true := by
  decide +kernel
theorem c3068tlr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tlr.values = true := by
  decide +kernel
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3068tll c3068tlr (by decide +kernel) c3068tll_closed c3068tlr_closed
theorem c3068trl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trl.values = true := by
  decide +kernel
theorem c3068trr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trr.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c3068trl c3068trr (by decide +kernel) c3068trl_closed c3068trr_closed
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 3848307497
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7000100307f0fc000c330300c3c033fc
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33fc00efc03ff3f2f00c803323cfc80ff2
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 3851507497
noncomputable def c3070tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc0cfcf3f3cf000c0c3033c0ff0
noncomputable def c3070tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cff4ffdfff70fd03070c103f43fd
noncomputable def c3070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3070tll c3070tlr
noncomputable def c3070trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xecfc8ff2ffcbf320ccb3323cc83f2
noncomputable def c3070trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfff3bc0ff33f3ce033b0ce0f38fce
noncomputable def c3070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3070trl c3070trr
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3070t⟩
theorem c3070tll_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tll.values = true := by
  decide +kernel
theorem c3070tlr_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tlr.values = true := by
  decide +kernel
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3070tll c3070tlr (by decide +kernel) c3070tll_closed c3070tlr_closed
theorem c3070trl_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070trl.values = true := by
  decide +kernel
theorem c3070trr_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070trr.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3070trl c3070trr (by decide +kernel) c3070trl_closed c3070trr_closed
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 3861107497
noncomputable def c3071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc10f3c033fc003040f30000c0f0303f0c030f0
noncomputable def c3071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccff3c3803ce3c33fc00e00ff4033203fcbcc0e
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3071t⟩
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tl.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tr.values = true := by
  decide +kernel
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 3867507497
noncomputable def c3072tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f00f3c3ff300fcc33f300c3c03c30cf0c33030000c03030fc0c3fc30
noncomputable def c3072tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fcfcff3fcfc0f3f33cfc0cff030fccc3f33ff0ccfc3f3f0fffc3f0fc
noncomputable def c3072tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c3072tlll c3072tllr
noncomputable def c3072tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd3cff4fcfd033f7ccfdff3f7c0fd3c3f400c1cfff3fffc003f7f0fd
noncomputable def c3072tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3323ccc8fc32030cbcc32ff0cbc0323c0cbfffdf3ff4fffd000cbf032
noncomputable def c3072tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3072tlrl c3072tlrr
noncomputable def c3072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c3072tll c3072tlr
noncomputable def c3072trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xef0038fff203fcbcff2fffcbc3f23cfcbff32f3cc8ff3200fcbf3f2
noncomputable def c3072trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ecfc380f0e3f03bfc0ef3c3bcc0e0f03bf00ecc038f00e0303b3c0e
noncomputable def c3072trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c3072trll c3072trlr
noncomputable def c3072trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcefff383fcefcf3bcfcecff3833ceccf3bccceffc3bc0cef0f38f3ce
noncomputable def c3072trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3cf3cf3f33ffccffcf3fff0f3c33ffc0ffc03cfc0f3fc3ff0cf
noncomputable def c3072trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c3072trrl c3072trrr
noncomputable def c3072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c3072trl c3072trr
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 6 3 2 0xfcfcc3f00), c3072t⟩
theorem c3072tlll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlll.values = true := by
  decide +kernel
theorem c3072tllr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tllr.values = true := by
  decide +kernel
theorem c3072tll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c3072tlll c3072tllr (by decide +kernel) c3072tlll_closed c3072tllr_closed
theorem c3072tlrl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlrl.values = true := by
  decide +kernel
theorem c3072tlrr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlrr.values = true := by
  decide +kernel
theorem c3072tlr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3072tlrl c3072tlrr (by decide +kernel) c3072tlrl_closed c3072tlrr_closed
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c3072tll c3072tlr (by decide +kernel) c3072tll_closed c3072tlr_closed
theorem c3072trll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trll.values = true := by
  decide +kernel
theorem c3072trlr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trlr.values = true := by
  decide +kernel
theorem c3072trl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c3072trll c3072trlr (by decide +kernel) c3072trll_closed c3072trlr_closed
theorem c3072trrl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trrl.values = true := by
  decide +kernel
theorem c3072trrr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trrr.values = true := by
  decide +kernel
theorem c3072trr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c3072trrl c3072trrr (by decide +kernel) c3072trrl_closed c3072trrr_closed
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c3072trl c3072trr (by decide +kernel) c3072trl_closed c3072trr_closed
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 3877107497
noncomputable def c3073t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33fc03efc03ff3f200cc8f3f203fc803fd00307c0fdfc3f00030cc0c030f00cff3c032
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3073t⟩
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073t.values = true := by
  decide +kernel
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 3880307497
noncomputable def c3074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff0cfcf3f0ffcf3c0ff000c0c3033c3ff0
noncomputable def c3074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fd03070c130f4cfd
noncomputable def c3074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c3074tll c3074tlr
noncomputable def c3074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb3f23fcbff23ccbf32c0c8332ccc83f2
noncomputable def c3074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffffbc0ff33f3fe03fb0fe0ff8ffe
noncomputable def c3074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3074trl c3074trr
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3074t⟩
theorem c3074tll_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tll.values = true := by
  decide +kernel
theorem c3074tlr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tlr.values = true := by
  decide +kernel
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c3074tll c3074tlr (by decide +kernel) c3074tll_closed c3074tlr_closed
theorem c3074trl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074trl.values = true := by
  decide +kernel
theorem c3074trr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074trr.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3074trl c3074trr (by decide +kernel) c3074trl_closed c3074trr_closed
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 3883507497
noncomputable def c3075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3ff033f3cfc33c3cf000c0c30f0c0ff0
noncomputable def c3075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdc3040fdc3f43fd
noncomputable def c3075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3075tll c3075tlr
noncomputable def c3075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fb3f23fcbff23ccbf32f0c8332ccc83f2
noncomputable def c3075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fffef03fccf0ffb3fec3f8cfef3f8ffe
noncomputable def c3075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3075trl c3075trr
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3075t⟩
theorem c3075tll_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tll.values = true := by
  decide +kernel
theorem c3075tlr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tlr.values = true := by
  decide +kernel
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3075tll c3075tlr (by decide +kernel) c3075tll_closed c3075tlr_closed
theorem c3075trl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075trl.values = true := by
  decide +kernel
theorem c3075trr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075trr.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3075trl c3075trr (by decide +kernel) c3075trl_closed c3075trr_closed
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 3893107497
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc100ff43ffc3ffc033fc00304f3f003fc0f0f0000c030f00cfc03ff0
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3fcffef0ff80ffe3c33c0ff2f00f8033203ff43ffd03ccbc0fe
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 5185907497
noncomputable def c3077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fdf0ff400c1c030403fd0cff333fc000c030f0cc3c3f3fc
noncomputable def c3077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33ffff2c000fc00fc3fcbcff2c0ccbc33203fc8fff2
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3077t⟩
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tl.values = true := by
  decide +kernel
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tr.values = true := by
  decide +kernel
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 5249907497
noncomputable def c3078tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcfcff330fcfc3f033fc0c3c330f0000c03030cc0c030fc
noncomputable def c3078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc803fdc0ff7c3fd003f700fdc000400c1c0307c0fd
noncomputable def c3078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c3078tll c3078tlr
noncomputable def c3078trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcbc3f23cfcbf3f2f0cc803f2f00c80332c0ccb03f2
noncomputable def c3078trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33cf00ffc03cf0cfc000fc003f3fc8fff2fffcbc00f
noncomputable def c3078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c3078trl c3078trr
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3078t⟩
theorem c3078tll_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tll.values = true := by
  decide +kernel
theorem c3078tlr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tlr.values = true := by
  decide +kernel
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c3078tll c3078tlr (by decide +kernel) c3078tll_closed c3078tlr_closed
theorem c3078trl_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078trl.values = true := by
  decide +kernel
theorem c3078trr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078trr.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c3078trl c3078trr (by decide +kernel) c3078trl_closed c3078trr_closed
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 5313907497
noncomputable def c3079tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccff330fc0cff330f0000c030300c3c030fc
noncomputable def c3079tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcb03fdf0ff700fd0030700c1003f403fd
noncomputable def c3079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c3079tll c3079tlr
noncomputable def c3079trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcbc3f203fc803f200ccb0332f0ccb03f2
noncomputable def c3079trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33cf00f3c33fc0033ffcbfff2c000fc00f
noncomputable def c3079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c3079trl c3079trr
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3079t⟩
theorem c3079tll_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tll.values = true := by
  decide +kernel
theorem c3079tlr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tlr.values = true := by
  decide +kernel
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c3079tll c3079tlr (by decide +kernel) c3079tll_closed c3079tlr_closed
theorem c3079trl_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079trl.values = true := by
  decide +kernel
theorem c3079trr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079trr.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c3079trl c3079trr (by decide +kernel) c3079trl_closed c3079trr_closed
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 5825907497
noncomputable def c3080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0c3f330fcfc3f030f0000c03030cc0c330f0
noncomputable def c3080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fdf03f403fdc0ff400fdfcff000c1c030700fd
noncomputable def c3080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c3080tll c3080tlr
noncomputable def c3080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff23cfcbf3f203fcb03f2c0ccbc33200fcbc3f2
noncomputable def c3080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c03ff00f3c33fc0333ffcbfff2c00cfc00f
noncomputable def c3080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c3080trl c3080trr
noncomputable def c3080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3080tl c3080tr
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3080t⟩
theorem c3080tll_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tll.values = true := by
  decide +kernel
theorem c3080tlr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tlr.values = true := by
  decide +kernel
theorem c3080tl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c3080tll c3080tlr (by decide +kernel) c3080tll_closed c3080tlr_closed
theorem c3080trl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080trl.values = true := by
  decide +kernel
theorem c3080trr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080trr.values = true := by
  decide +kernel
theorem c3080tr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c3080trl c3080trr (by decide +kernel) c3080trl_closed c3080trr_closed
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3080tl c3080tr (by decide +kernel) c3080tl_closed c3080tr_closed
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 8257907497
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc83f23ff00c10ff4c3c3cf0ff000c0cf000f0cfc
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3ffc3003ff03f00cf03f30cc0f
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
