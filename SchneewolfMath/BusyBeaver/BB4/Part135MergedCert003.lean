import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3082M : Machine 4 := unpackMachine4 8897907497
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3320fc80c133f0ffc0ff4c3c0cf0cf000c03303fc0f3c
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 8974707497
noncomputable def c3083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4ffc00040c133c0ff000c0c303cc0cfc
noncomputable def c3083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0f0fc80ce0ff40320cc800f
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  decide +kernel
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 8981107497
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4ffc0304ff000c033033c0cfc
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0ce0ff43320fcbc0f
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 8984307497
noncomputable def c3085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0cc83f203f43fd00c80ce
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3085t⟩
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  decide +kernel
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 8987507497
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0ce0cc83f2f03cf3d0304c3d33f003033c0ff03ff03fd
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 9000307497
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0fe0cc83f2f03cf3d0304c3d33f003033c0ff03ff03fd
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 9013107497
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00c10f04ff000c0cf00fc0cfc
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0fe0ff43320fcbc0f
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 9016307497
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f04cfc00c0cf03fc0ffc
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0fe0ff43320fcbc0f
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 9019507497
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0fe0cc83f2f03cf3d0304c3d33f003033c0ff03ff03fd
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 10245107497
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03073f03fc0cfcc3c0cf000c303003c03f0
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30e3c3bc0f0cc83f20f04fc10ff4c0e
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 10248307497
noncomputable def c3092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c103f40c13ff3001c304ff0ffc0cf000c3c30f3c0cfc
noncomputable def c3092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3c383cef03cf320fc8c320ff4ffd0cc8c0e
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3092t⟩
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  decide +kernel
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 10267507497
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cc0e0cc83f20038f0e
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 10270707497
noncomputable def c3094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cf0e0cc83f2303800f
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3094t⟩
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tl.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tr.values = true := by
  decide +kernel
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 10277107497
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cfc3ff00c1f3c0ff000c3c3033c3ff0
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0ffbc0ff33cc3e3ff43320fc8f3e
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 10280307497
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307c010304cfc00c0cf03fc0ffc
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cc3e0ff43320fc8f3e
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 10293107497
noncomputable def c3097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc00fc00c00f033c0cfc
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3cf8c0f0fc803e30fbc0f
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3097t⟩
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tl.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 10296307497
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cf3e0fc8c3ef03c3fd03040fd33f003033c0ff03ff0332
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 10299507497
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0fe30f8f3ef03c33203043fd33f003033c0ff03ff03f2
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 10302707497
noncomputable def c3100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c0cff33fc0f30f8f3efc3c33203043fd33f003033c0ff03ff03f2
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3100t⟩
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  decide +kernel
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 11585907497
noncomputable def c3101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00c10ff4ff000c033033c0cfc
noncomputable def c3101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f000c00f303cf0f
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3101t⟩
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  decide +kernel
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 11649907497
noncomputable def c3102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc103f4ffc000430133c0ff000c0c303cc0cfc
noncomputable def c3102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f000c00f00c83320fc8c0f
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3102t⟩
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  decide +kernel
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 11713907497
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 11905907497
noncomputable def c3104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4cfc00c0cf03fc0ffc
noncomputable def c3104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f000c00f303cf0f
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  decide +kernel
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  decide +kernel
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 11969907497
noncomputable def c3105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4ffc00040c133c0ff000c0c303cc0cfc
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3105t⟩
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 12033907497
noncomputable def c3106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3106t⟩
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  decide +kernel
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 12225907497
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0fc8033003fc0f
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 12545907497
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00c10f04ff000c00f033c0cfc
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0fc8033003fc0f
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 12609907497
noncomputable def c3109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4cfc00c0cf03fc0ffc
noncomputable def c3109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3109t⟩
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tl.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tr.values = true := by
  decide +kernel
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 14337907497
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fd00cc803fd0030700c1c0ff433fcccff330f0000c030f0fc0f3f3fc
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffc000fc003fc00cfff2fffcb0ff2f0cc80ff2f3fc80003
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 14465907497
noncomputable def c3111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0033c3fc03fd00cc80ff2fc0f033fc000c030f03c0f000c1
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3111t⟩
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111t.values = true := by
  decide +kernel
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 14977907497
noncomputable def c3112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc033203fcbf0330cff000c1000c030f0fc0f003fd
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3112t⟩
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112t.values = true := by
  decide +kernel
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 15297907497
noncomputable def c3113t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc033203fcbf0330cff000c1000c030f0fc0f003fd
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3113t⟩
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113t.values = true := by
  decide +kernel
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 15371507497
noncomputable def c3114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf004cfcf3f0ffcf3c0ff000c0c3033c3ff0
noncomputable def c3114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb3fd3ff7ffdc3f7cfdc307c3d03f43fd
noncomputable def c3114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3114tll c3114tlr
noncomputable def c3114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bff2003b00e0fcb3f2ccc8f32fcc8ff2
noncomputable def c3114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffffcef0ffcff0f3b3cec338ccef338fce
noncomputable def c3114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3114trl c3114trr
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3114t⟩
theorem c3114tll_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tll.values = true := by
  decide +kernel
theorem c3114tlr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tlr.values = true := by
  decide +kernel
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3114tll c3114tlr (by decide +kernel) c3114tll_closed c3114tlr_closed
theorem c3114trl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trl.values = true := by
  decide +kernel
theorem c3114trr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trr.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3114trl c3114trr (by decide +kernel) c3114trl_closed c3114trr_closed
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 15384307497
noncomputable def c3115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc010f3f033fcfc0043cf0000c033300c3c030fc
noncomputable def c3115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333dfc0f43c3dff0f7fcc1fcc0400c1fc304303d
noncomputable def c3115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c3115tll c3115tlr
noncomputable def c3115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30e03fc8f00e3f0380332033f403fd030c803f2
noncomputable def c3115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3fcf33f3c3fcf03f3c3380cce3f338fc3f
noncomputable def c3115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c3115trl c3115trr
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c3115t⟩
theorem c3115tll_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tll.values = true := by
  decide +kernel
theorem c3115tlr_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tlr.values = true := by
  decide +kernel
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c3115tll c3115tlr (by decide +kernel) c3115tll_closed c3115tlr_closed
theorem c3115trl_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115trl.values = true := by
  decide +kernel
theorem c3115trr_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115trr.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c3115trl c3115trr (by decide +kernel) c3115trl_closed c3115trr_closed
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 15387507497
noncomputable def c3116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004cfc3ff0cf000c0c303cc0ff0
noncomputable def c3116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdf3f7c3d0307cc1ff07f3d
noncomputable def c3116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c3116tll c3116tlr
noncomputable def c3116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800e00c83320fc8c0e
noncomputable def c3116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffce333bcce3f3bc3f
noncomputable def c3116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3116trl c3116trr
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3116t⟩
theorem c3116tll_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tll.values = true := by
  decide +kernel
theorem c3116tlr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tlr.values = true := by
  decide +kernel
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c3116tll c3116tlr (by decide +kernel) c3116tll_closed c3116tlr_closed
theorem c3116trl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116trl.values = true := by
  decide +kernel
theorem c3116trr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116trr.values = true := by
  decide +kernel
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3116trl c3116trr (by decide +kernel) c3116trl_closed c3116trr_closed
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 15400307497
noncomputable def c3117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdfff40c1f0f7cfd33f0ffc00c0cf03fc3c01
noncomputable def c3117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcff33fbcfe0fc8c3ef0f8ffe
noncomputable def c3117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3117tl c3117tr
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3117t⟩
theorem c3117tl_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tl.values = true := by
  decide +kernel
theorem c3117tr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tr.values = true := by
  decide +kernel
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3117tl c3117tr (by decide +kernel) c3117tl_closed c3117tr_closed
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 15403507497
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdfff4cfd0307c3df3f4cfc3ff0cf000c3c303fc3c01
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3f8c3e0cc83f2f0f83fe
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 15413107497
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0307ffcf007c3d0ff0cfcf3f0ff000c0cf003f0ffc
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff3ff8cfef3f8c3e0cc83f2f0fbffe
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 15416307497
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd0f07c3d33f4ffcf004ff000c0cf033f00c1
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0ffc3e33f83f2fff433230fbcfe
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 15419507497
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4332f0f7cfd0ff4ffcf004ff000c0cf033f00c1
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe30fbc3e03f83fe
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 16645107497
noncomputable def c3122tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xd3350000364f000070000cd1051950000364f195c8000003000000000000c0192c700000300ccb1c00000c033dc800000300
noncomputable def c3122tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d9a9fee5e6139de90dfee570e77d00003cdf000077fb971680001fb97164f0766a0000df48d33a800037d219de90dfee570
noncomputable def c3122tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30068136252) c3122tlll c3122tllr
noncomputable def c3122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0xab9ddfee586979df40dfedc991d9ddfee5869400007fb95a411d95c000348874cf70000d221677d037fb7264000000334f1d5192c00033c774ccb0000cf1d677d000dfcfb37d260037fb88007b800dfee2000100dfee5b000000000310040000ee5c4f1d
noncomputable def c3122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 754722386049412) c3122tll c3122tlr
noncomputable def c3122trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3b95a1c0800000cd3c702000025c4f1c0b4ccb00000702df4cc00df8aa400070dfeecb95192c00001c08000000310702
noncomputable def c3122trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d9dc37fbd25801d90034aa5e0001c37e2b99b35190033d42ed33dc0000203800007fbb101e6546400cf50bb7d330033d42e
noncomputable def c3122trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 130116034234382) c3122trll c3122trlr
noncomputable def c3122trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x765fee5df1d9ab90dfef797e6ae437fbde5c01d90000d737cd46400002c3f7d3300000b0fdf4cc0003ddfeae770037f4ee66ae7b961ab7b9ab9ee586adedf4cc00d2ab7b9df40df8a6ce1d9ddfedca74aae777fb729d200767b961ab79951900000b0f
noncomputable def c3122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 455146508691150) c3122trl c3122trr
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2031523193513) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x37fbee5c5fee50037c00cd0000c0000), (unpackWindows 20 3 6 0xe6ae59ab9ab9df4cf71d9df9df4677d37d33ab9a8766acd4659519007647657d33514654d332d464b0001c0000), c3122t⟩
theorem c3122tlll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlll.values = true := by
  decide +kernel
theorem c3122tllr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tllr.values = true := by
  decide +kernel
theorem c3122tll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30068136252) c3122tlll c3122tllr (by decide +kernel) c3122tlll_closed c3122tllr_closed
theorem c3122tlr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlr.values = true := by
  decide +kernel
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 754722386049412) c3122tll c3122tlr (by decide +kernel) c3122tll_closed c3122tlr_closed
theorem c3122trll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trll.values = true := by
  decide +kernel
theorem c3122trlr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trlr.values = true := by
  decide +kernel
theorem c3122trl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 130116034234382) c3122trll c3122trlr (by decide +kernel) c3122trll_closed c3122trlr_closed
theorem c3122trr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trr.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 455146508691150) c3122trl c3122trr (by decide +kernel) c3122trl_closed c3122trr_closed
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2031523193513) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 16648307497
noncomputable def c3123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd00ff7c0fd00304c0fd3c3f7f0fc0cff030f0000c3f0303c3f3c001
noncomputable def c3123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0fcf0ff0cf38f3cefcf3bf3f203fc833f2fc0c803323cfcbf00e
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3123t⟩
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 2) c3123tl.values = true := by
  decide +kernel
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 2) c3123tr.values = true := by
  decide +kernel
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 2) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 16651507497
noncomputable def c3124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3ff033f3cfc33c3cf000c0c30f0c0ff0
noncomputable def c3124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3fd3ff7ffd33f7cfdc3040fdc3f43fd
noncomputable def c3124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3124tll c3124tlr
noncomputable def c3124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3f23fcbff23ccbf32f0c8332ccc83f2
noncomputable def c3124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffffcef0ffcff0f3b3ce033b0cef338fce
noncomputable def c3124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3124trl c3124trr
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3124t⟩
theorem c3124tll_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tll.values = true := by
  decide +kernel
theorem c3124tlr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tlr.values = true := by
  decide +kernel
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3124tll c3124tlr (by decide +kernel) c3124tll_closed c3124tlr_closed
theorem c3124trl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124trl.values = true := by
  decide +kernel
theorem c3124trr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124trr.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3124trl c3124trr (by decide +kernel) c3124trl_closed c3124trr_closed
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 16667507497
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x643823c56045e794f15de779e5000001be6762bccef3be80000000c804000699799d8af20022fa0003a34cbd0000f3d32f40003806f8cc000000006000038003790000fa65e3322bca2f3be8
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78cf4c5df01e2000d6fc078a34c5df000e0469918f15811acb23c5779eb2c8003de7a64601e28bcf4b80004f4ca1e01e200234b8f15800040e0000cbcce08000699438200008d32878078cef3d2e
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14627714) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e7a023579df4cb81179de68bcc037cf4c469800200018000), (unpackWindows 4 3 5 0x1e278ac0038000), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14627714) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 16670707497
noncomputable def c3126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320cfc803fd3c3f7f0fdfc0cbf0fc0cff030f0000c3f0303c3f000c1
noncomputable def c3126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3f3c3fc3f3ffc0fc0f3f3fcfcf3cefcf3bf00efcfc80ff20cf38f03f
noncomputable def c3126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3126tl c3126tr
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3126t⟩
theorem c3126tl_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126tl.values = true := by
  decide +kernel
theorem c3126tr_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126tr.values = true := by
  decide +kernel
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3126tl c3126tr (by decide +kernel) c3126tl_closed c3126tr_closed
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 16677107497
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd0cff000c13c3f4f0fc000c3f0300c3c3f0fc
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3cffbf3fefc0fff03efc0c8033203fc833fe
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 16680307497
noncomputable def c3128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd0307c3df3f4cfc3ff0cf000c3c303fc3c01
noncomputable def c3128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0ffc3e33f83f2f0c833230fbcfe
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3128t⟩
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  decide +kernel
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 16683507497
noncomputable def c3129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80c133f7cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3129t⟩
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 16693107497
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0304ffcfff03c1f3f0ff033f0cf000c3c300fc03fc
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffffbc3ff3ffcfe0ff83f2f0c8332f0f8ffe
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 16696307497
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0f04cfdf3f4cfc3ff0cf000c3c303fc00c1
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3ff0fbcfef0c83320fc83fe
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 16699507497
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80c133f7cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 16702707497
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff00cc80ff2fc0f800c1000c030f00cff003fd
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 18113907497
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fff003fc0fff3f200cc8f3f203fc803fd00307c0fdfc3f00030cc0c030f00cff3c032
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 20481907497
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cc83f2f0fcffc0304ff000c0cf033f03fd
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 21765107497
noncomputable def c3136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffc03040fd03f0cfc00c0cf03fc03fc
noncomputable def c3136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0f38c3f3ff43320fcbc3f
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3136t⟩
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tl.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tr.values = true := by
  decide +kernel
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 21768307497
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f23ff43320f38cfd03040fd33f003033c0ff03ff03fd
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 21771507497
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c103f4cfd3fc0cfc00c0c3033c0ffc
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f3bc3ff3fc00e00c83320fc80ce
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 21774707497
noncomputable def c3139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f4cfc00c0cf03fc0ffc
noncomputable def c3139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f0cc83f20f380ff
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3139t⟩
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tl.values = true := by
  decide +kernel
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tr.values = true := by
  decide +kernel
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 21781107497
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4ffc0304ff000c033033c0cfc
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc3ce3ff43320fcbc3f
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 21784307497
noncomputable def c3141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0cc83f20ff4ffd00c83ce
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tl.values = true := by
  decide +kernel
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tr.values = true := by
  decide +kernel
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 21787507497
noncomputable def c3142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83ce33f4ffc0304ff000c0cf033f03fd
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  decide +kernel
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 21797107497
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83fe33f4ffc0304ff000c0cf033f03fd
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 21800307497
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83fe33f4ffc0304ff000c0cf033f03fd
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 21803507497
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4cfc3ff0cf000c3c303fc00c1
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe0cc83f2f0f83fe
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 21806707497
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c133f4cfc00c0cf03fc0ffc
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0cc83f20ff8cff
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 21813107497
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304ff000c0cf00fc0cfc
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f20ff4ffd0cc83fe
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 21816307497
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f23ff43320ff8cfd03043c133f003033c0ff03ff03fd
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 21819507497
noncomputable def c3149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83fe33f4ffc0304ff000c0cf033f03fd
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3149t⟩
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  decide +kernel
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 23051507497
noncomputable def c3150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff0cfcf3f0ffcf3c0ff000c0c3033c3ff0
noncomputable def c3150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffd00c83fdc3040fdc3f73fd
noncomputable def c3150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3150tll c3150tlr
noncomputable def c3150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xceffc800ec03b3f23ccbf320fc8ff2
noncomputable def c3150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff3bc3ff3ff3ce333bcce0f38fce
noncomputable def c3150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3150trl c3150trr
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3150t⟩
theorem c3150tll_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tll.values = true := by
  decide +kernel
theorem c3150tlr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tlr.values = true := by
  decide +kernel
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3150tll c3150tlr (by decide +kernel) c3150tll_closed c3150tlr_closed
theorem c3150trl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trl.values = true := by
  decide +kernel
theorem c3150trr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trr.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3150trl c3150trr (by decide +kernel) c3150trl_closed c3150trr_closed
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 23067507497
noncomputable def c3151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccce0cc83f20c38fce
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3151t⟩
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  decide +kernel
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 23080307497
noncomputable def c3152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c1f0f4cfc00c0cf03fc0ffc
noncomputable def c3152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfefff43320fc8ffe
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3152t⟩
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tl.values = true := by
  decide +kernel
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tr.values = true := by
  decide +kernel
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 23083507497
noncomputable def c3153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80c133f7cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3153t⟩
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tl.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tr.values = true := by
  decide +kernel
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 23086707497
noncomputable def c3154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3154t⟩
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  decide +kernel
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 23093107497
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffe0fc8cfe0ffbc3f
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 23096307497
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 23099507497
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0ff83f233f8ffe0ff4ffc0304ff000c0cf033f0332
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 23102707497
noncomputable def c3158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3158t⟩
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  decide +kernel
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 24385907497
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03043fd03f0cfc00c0cf03fc03fc
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 24449907497
noncomputable def c3160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c103f4cfc00c0cf03fc0ffc
noncomputable def c3160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83c3f0ffcff
noncomputable def c3160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3160tl c3160tr
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160tl_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tl.values = true := by
  decide +kernel
theorem c3160tr_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tr.values = true := by
  decide +kernel
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3160tl c3160tr (by decide +kernel) c3160tl_closed c3160tr_closed
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 24705907497
noncomputable def c3161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00c10ff4ff000c033033c0cfc
noncomputable def c3161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c3161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3161tl c3161tr
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3161t⟩
theorem c3161tl_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tl.values = true := by
  decide +kernel
theorem c3161tr_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tr.values = true := by
  decide +kernel
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3161tl c3161tr (by decide +kernel) c3161tl_closed c3161tr_closed
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 24769907497
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f0cc83f20f0ccff
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 24833907497
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 25025907497
noncomputable def c3164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3164t⟩
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  decide +kernel
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 25345907497
noncomputable def c3165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00c10f04ff000c0cf00fc0cfc
noncomputable def c3165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83f3f0ffcff
noncomputable def c3165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3165tl c3165tr
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3165t⟩
theorem c3165tl_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tl.values = true := by
  decide +kernel
theorem c3165tr_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tr.values = true := by
  decide +kernel
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3165tl c3165tr (by decide +kernel) c3165tl_closed c3165tr_closed
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 25409907497
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f04cfc00c0cf03fc0ffc
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83f3f0ffcff
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 25473907497
noncomputable def c3167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3167t⟩
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  decide +kernel
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 5313907597
noncomputable def c3168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3f200c8332000c0fd3ff00c13fc003030c0cf033f03fd
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3168t⟩
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  decide +kernel
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 16670707597
noncomputable def c3169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f433fc00304f0fdfc0f0f0fc000c3f0300c3c3f0fc
noncomputable def c3169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e3cfcbf3f203fcbf0f2fc0c803323c3c833f2
noncomputable def c3169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3169tll c3169tlr
noncomputable def c3169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33ffc0fc333f3ccfff3cefc33833ce3cf38f03f
noncomputable def c3169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cffcf3fffcffcf0ff0fcfcff3fffcfff0ff
noncomputable def c3169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c3169trl c3169trr
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3169t⟩
theorem c3169tll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tll.values = true := by
  decide +kernel
theorem c3169tlr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlr.values = true := by
  decide +kernel
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3169tll c3169tlr (by decide +kernel) c3169tll_closed c3169tlr_closed
theorem c3169trl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trl.values = true := by
  decide +kernel
theorem c3169trr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trr.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c3169trl c3169trr (by decide +kernel) c3169trl_closed c3169trr_closed
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 18113907597
noncomputable def c3170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccbc0fd00ff7c032fc3f033fc000c330300c3c000c1
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33ff3cffff3fffc0fcf0fffcfc80ff2fc00ff0ff
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3170t⟩
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tl.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 18305907597
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03043fd30f3c3c00c0cf03fc0cfc
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 18945907597
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4ffc0304cfc00c0cf03fc3cfc
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcbc33f0ffcff
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 69115277
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f383320ff403200380c103303cc3fc003030c0cf000300fd
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 72315277
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103303cc0004ff000c0c3033c000c
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303383ce030c33203f43fd00c800e
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 75515277
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303383ce0cc83fd00c800e03040cc0f30cf000c0c303fc00fd
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 85115277
noncomputable def c3176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383c30c3833200380ce03040cc0f30cf000c03303fc03fd
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3176t⟩
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  decide +kernel
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 88315277
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30103303cc0004cf000c0c303cc0ff0
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c380ce0f3833203f43fd00c800e
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 91515277
noncomputable def c3178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303383ce0cc83fd00c800e03040cc0f30cf000c0c303fc00fd
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3178t⟩
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  decide +kernel
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 94715277
noncomputable def c3179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f303f000c00f033c0ff0
noncomputable def c3179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0c0ce0ff433200383ce
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3179t⟩
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tl.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tr.values = true := by
  decide +kernel
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 101115277
noncomputable def c3180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0c03000ccc033030f0000c03030cc0c330f0
noncomputable def c3180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff700fd303f700c1c0f30c3cc0030400fd
noncomputable def c3180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c3180tll c3180tlr
noncomputable def c3180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f8003ec00fb033230ff4c03200cc8c332
noncomputable def c3180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0f0fc333f0c33c300f0f03c330f0c0fc3
noncomputable def c3180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c3180trl c3180trr
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3180t⟩
theorem c3180tll_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tll.values = true := by
  decide +kernel
theorem c3180tlr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tlr.values = true := by
  decide +kernel
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c3180tll c3180tlr (by decide +kernel) c3180tll_closed c3180tlr_closed
theorem c3180trl_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180trl.values = true := by
  decide +kernel
theorem c3180trr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180trr.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c3180trl c3180trr (by decide +kernel) c3180trl_closed c3180trr_closed
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 117115277
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fe0cc83c10ff403e0f30ff00330cf000c00f00fc00c1
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 120315277
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c03e0ff433203f83cc0304ff000c0cf003303c1
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 123515277
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c032303f403cc00307c0fdf0330f00c3033030f0000c33030cc03030cc
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c303f0c33c3300f800feccf0f30f200fcbc0f200cc8c0f20c3cb003e
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 126715277
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f30ff000c0c3033c000c
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c03e0ff40320cc80fe
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 14145915297
noncomputable def c3185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f40c1c3073cc33303cc3f300ccffc0c0cf3c003030c0cf03fc30cc
noncomputable def c3185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f3f0c03f03fc3c33ccb0030cc83fdcff4ffdcccb3c3
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3185t⟩
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tl.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tr.values = true := by
  decide +kernel
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 15425915297
noncomputable def c3186t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00ff4033203f0c00c1000c030f000f30303d
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c3186t⟩
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186t.values = true := by
  decide +kernel
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 5185915437
noncomputable def c3187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcf3c0ff000c3c3033c3ff0
noncomputable def c3187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03070c133f4ffcf3f03fccff3ffc
noncomputable def c3187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3187tll c3187tlr
noncomputable def c3187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ccbf32000c332cff4ffdfff7332
noncomputable def c3187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3f0ffc3003f0cf
noncomputable def c3187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3187trl c3187trr
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3187t⟩
theorem c3187tll_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tll.values = true := by
  decide +kernel
theorem c3187tlr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tlr.values = true := by
  decide +kernel
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3187tll c3187tlr (by decide +kernel) c3187tll_closed c3187tlr_closed
theorem c3187trl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trl.values = true := by
  decide +kernel
theorem c3187trr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trr.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3187trl c3187trr (by decide +kernel) c3187trl_closed c3187trr_closed
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 7745915437
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0fffd0cc83cf0ff4cfdf3f7ffc0ff0ffc0304ffd
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 9025915437
noncomputable def c3189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c3189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c3189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3189tll c3189tlr
noncomputable def c3189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd030433d3cf4cfd
noncomputable def c3189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0cc80c30f0cccf
noncomputable def c3189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3189trl c3189trr
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3189t⟩
theorem c3189tll_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tll.values = true := by
  decide +kernel
theorem c3189tlr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tlr.values = true := by
  decide +kernel
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3189tll c3189tlr (by decide +kernel) c3189tll_closed c3189tlr_closed
theorem c3189trl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trl.values = true := by
  decide +kernel
theorem c3189trr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trr.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3189trl c3189trr (by decide +kernel) c3189trl_closed c3189trr_closed
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 11585915437
noncomputable def c3190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff0fcc00f000c3c300cc0cf0
noncomputable def c3190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fcf0f0f3cfcf0cfc
noncomputable def c3190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3190tll c3190tlr
noncomputable def c3190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fff4332000c3fd0f04cfdf3f4ffd
noncomputable def c3190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c3cf3f3c30f003cc0ff03cf0f
noncomputable def c3190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3190trl c3190trr
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3190t⟩
theorem c3190tll_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tll.values = true := by
  decide +kernel
theorem c3190tlr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tlr.values = true := by
  decide +kernel
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3190tll c3190tlr (by decide +kernel) c3190tll_closed c3190tlr_closed
theorem c3190trl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190trl.values = true := by
  decide +kernel
theorem c3190trr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190trr.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3190trl c3190trr (by decide +kernel) c3190trl_closed c3190trr_closed
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 20545915437
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc0ff000c3c3033c0c3c
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3320f0c3ff33f7cfdfff00c10f043fd
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 21825915437
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f0cf000c3c303fc00fc
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3320f0c3ff0ff4ffd0f04cfdf3f7ffd
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 5185915457
noncomputable def c3193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0033ff43320f0ccfd0304c3d03f003033c0ff00ff03fd
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3193t⟩
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  decide +kernel
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 7745915457
noncomputable def c3194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033cffd33f43fd0cc8c3d0ff00c13fc00300cc0cf003f0f3d
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3194t⟩
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  decide +kernel
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 9025915457
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f43fc0c040c133c0ff000c0c303cc00fc
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cc83c3033cffd03f4cfd0ff4032
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 10305915457
noncomputable def c3196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cc83fd3ff43c330f43fc0304ff000c0cf003f0cfd
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3196t⟩
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  decide +kernel
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 11585915457
noncomputable def c3197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc03043f000c00f033c0ff0
noncomputable def c3197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c33233f43fd3ff4303
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3197t⟩
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tl.values = true := by
  decide +kernel
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tr.values = true := by
  decide +kernel
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 15425915457
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cc83fd3ff43c330f43fc0304ff000c0cf003f0cfd
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 20545915457
noncomputable def c3199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fcffd33f43fd0cc83c10ff00c13fc003033c03f003f0c3d
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3199t⟩
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  decide +kernel
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 21825915457
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3ff4cfd0ff43320f043fc0304ff000c0cf003f0c3d
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 24385915457
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cc83fd3ff43c330f43fc0304ff000c0cf003f0cfd
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 75515477
noncomputable def c3202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc003f300fc303f030f0000c03030cc0c330f0
noncomputable def c3202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd303f403fdc0ff400fd30ff000c1c030700fd
noncomputable def c3202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c3202tll c3202tlr
noncomputable def c3202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0c03b300e0c338c332300c80332c0cc8c00e
noncomputable def c3202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33c3c0f0cc3c30cf0c0fc3
noncomputable def c3202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c3202trl c3202trr
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c3202t⟩
theorem c3202tll_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tll.values = true := by
  decide +kernel
theorem c3202tlr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tlr.values = true := by
  decide +kernel
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c3202tll c3202tlr (by decide +kernel) c3202tll_closed c3202tlr_closed
theorem c3202trl_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202trl.values = true := by
  decide +kernel
theorem c3202trr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202trr.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c3202trl c3202trr (by decide +kernel) c3202trl_closed c3202trr_closed
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 91515477
noncomputable def c3203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03f03fc0304cf000c0c303cc0ff0
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c38cce3f38c0e00c8332003830e
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3203t⟩
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tl.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 117115477
noncomputable def c3204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c30cc8c3e33f83fc0304ff000c0cf003f03fd
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3204t⟩
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  decide +kernel
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 120315477
noncomputable def c3205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e0ff433233f83fc0304ff000c0cf003f00fd
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3205t⟩
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  decide +kernel
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 123515477
noncomputable def c3206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03043fd03f0cfc00c0cf03fc03fc
noncomputable def c3206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c3206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3206tl c3206tr
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206tl_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tl.values = true := by
  decide +kernel
theorem c3206tr_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tr.values = true := by
  decide +kernel
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3206tl c3206tr (by decide +kernel) c3206tl_closed c3206tr_closed
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 5185915497
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x332cff4ffdc3073fc03043fdc3f3ff003f3cf000c0cf03fc03fc
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003f3c33f0f0033cc80030f0f00f
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 11585915497
noncomputable def c3208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43fc0304ff000c033033c00fc
noncomputable def c3208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cc0f000c3c3003c30f
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3208t⟩
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  decide +kernel
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 15425915497
noncomputable def c3209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00ff4033203f0c00c1000c030f000ff0f03d
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3209t⟩
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209t.values = true := by
  decide +kernel
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 20545915497
noncomputable def c3210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cc83c330fc3fc0304ff000c0cf003f03fd
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3210t⟩
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  decide +kernel
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 21825915497
noncomputable def c3211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30ff433230fc3fc0304ff000c0cf003f00fd
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3211t⟩
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  decide +kernel
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 24385915497
noncomputable def c3212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43fc0304ff000c0cf003f0332
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3212t⟩
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  decide +kernel
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 197115277
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f383320ff403200380c103303cc3fc003030c0cf000300fd
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 203515217
noncomputable def c3214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0f0c00e00c833203380c103f4cf000c0c303fc03fd
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3214t⟩
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  decide +kernel
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 2766715217
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d03f43fd3fc000100c0c3033c00c1
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c00300380ce0f380c3
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 4046715217
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff4ff000c0c3033c00c1
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00300380ce0f383c3
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 5326715217
noncomputable def c3217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c00303383ce0f0c03203f43fd3fc003030c0cf00304332
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3217t⟩
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  decide +kernel
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 7886715217
noncomputable def c3218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c3ce0f0c30f0cc80c10ff4cf000c03303fc00ce
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3218t⟩
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  decide +kernel
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 9166715217
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00043010304cf000c0c303cc0ff0
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c3ce00c833203383c3
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 10446715217
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3833203383c30ff40c103f4cf000c0c303fc0032
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 15566715217
noncomputable def c3221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d03f4cfd3fc0c0100c0c3033c00c1
noncomputable def c3221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c300fc0ff03383ce00c83320038003
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3221t⟩
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tl.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tr.values = true := by
  decide +kernel
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 16846715217
noncomputable def c3222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13fc3ff00304cf000c0c30f0c3cf0
noncomputable def c3222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc803230cb3fdc3f4cfd0ff4ffd
noncomputable def c3222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3222tll c3222tlr
noncomputable def c3222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030f3b3ce3f3b0ce3cc8c0e0338cce
noncomputable def c3222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fcf0cfc300fc0ff
noncomputable def c3222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3222trl c3222trr
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3222t⟩
theorem c3222tll_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tll.values = true := by
  decide +kernel
theorem c3222tlr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tlr.values = true := by
  decide +kernel
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3222tll c3222tlr (by decide +kernel) c3222tll_closed c3222tlr_closed
theorem c3222trl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222trl.values = true := by
  decide +kernel
theorem c3222trr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222trr.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3222trl c3222trr (by decide +kernel) c3222trl_closed c3222trr_closed
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 18126715217
noncomputable def c3223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7032
noncomputable def c3223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3223tll c3223tlr
noncomputable def c3223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc03c3383cecf3bc03
noncomputable def c3223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30ffc3f03ffcff
noncomputable def c3223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c3223trl c3223trr
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3223t⟩
theorem c3223tll_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tll.values = true := by
  decide +kernel
theorem c3223tlr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tlr.values = true := by
  decide +kernel
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3223tll c3223tlr (by decide +kernel) c3223tll_closed c3223tlr_closed
theorem c3223trl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223trl.values = true := by
  decide +kernel
theorem c3223trr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223trr.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c3223trl c3223trr (by decide +kernel) c3223trl_closed c3223trr_closed
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 20686715217
noncomputable def c3224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3833203383c30f04ff00304cf000c00f00fc03fd
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3224t⟩
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  decide +kernel
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 21966715217
noncomputable def c3225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c303383ce00fc3c10ff4ff000c0cf00304332
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3225t⟩
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  decide +kernel
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 24526715217
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f43fd00c8ff000c0c3033c00c1
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0c303383ce000c3c3
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 222715277
noncomputable def c3227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332303c8c0fd00ff4c032cc03030cc000c330300c3c000c1
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c303f0f330303c0c33c30c00f300330038c0ce00f383303
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3227t⟩
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tl.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 229115277
noncomputable def c3228t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c33c3ccf0cc0fe00cc8c03e00ff803fd00304c0fdcc0300030cc0c030f00c330c032
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3228t⟩
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228t.values = true := by
  decide +kernel
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 5352315217
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f40fd33f4ff000c0c3033c00c1
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c3fe00c833203f8003
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 18152315217
noncomputable def c3230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c304c3df3c0ff000c0c3033c3ff0
noncomputable def c3230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332ccc8ffd33f43fdcff7ffd
noncomputable def c3230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3230tll c3230tlr
noncomputable def c3230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f3fe03fb0fe0ffbc03
noncomputable def c3230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c3230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3230trl c3230trr
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3230t⟩
theorem c3230tll_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tll.values = true := by
  decide +kernel
theorem c3230tlr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tlr.values = true := by
  decide +kernel
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3230tll c3230tlr (by decide +kernel) c3230tll_closed c3230tlr_closed
theorem c3230trl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230trl.values = true := by
  decide +kernel
theorem c3230trr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230trr.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3230trl c3230trr (by decide +kernel) c3230trl_closed c3230trr_closed
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 2795515217
noncomputable def c3231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff7c320ccb3fd33f7cfd0ff4ffd
noncomputable def c3231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3231tll c3231tlr
noncomputable def c3231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80fefcc8c3ef0fb0fe
noncomputable def c3231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cfc3fff83c3cf0ffc3
noncomputable def c3231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3231trl c3231trr
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3231t⟩
theorem c3231tll_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tll.values = true := by
  decide +kernel
theorem c3231tlr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tlr.values = true := by
  decide +kernel
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3231tll c3231tlr (by decide +kernel) c3231tll_closed c3231tlr_closed
theorem c3231trl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231trl.values = true := by
  decide +kernel
theorem c3231trr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231trr.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3231trl c3231trr (by decide +kernel) c3231trl_closed c3231trr_closed
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 4075515217
noncomputable def c3232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7c32
noncomputable def c3232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3232tll c3232tlr
noncomputable def c3232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe30fbc3e03f8cfe
noncomputable def c3232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3ffc30f0f3c33f0c3cf
noncomputable def c3232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3232trl c3232trr
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3232t⟩
theorem c3232tll_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tll.values = true := by
  decide +kernel
theorem c3232tlr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tlr.values = true := by
  decide +kernel
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3232tll c3232tlr (by decide +kernel) c3232tll_closed c3232tlr_closed
theorem c3232trl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232trl.values = true := by
  decide +kernel
theorem c3232trr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232trr.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3232trl c3232trr (by decide +kernel) c3232trl_closed c3232trr_closed
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3233M : Machine 4 := unpackMachine4 5355515217
noncomputable def c3233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff4032
noncomputable def c3233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3233tll c3233tlr
noncomputable def c3233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe000c3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cfcf0cfc3ff0f0cf
noncomputable def c3233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3233trl c3233trr
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3233t⟩
theorem c3233tll_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tll.values = true := by
  decide +kernel
theorem c3233tlr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tlr.values = true := by
  decide +kernel
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3233tll c3233tlr (by decide +kernel) c3233tll_closed c3233tlr_closed
theorem c3233trl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233trl.values = true := by
  decide +kernel
theorem c3233trr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233trr.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3233trl c3233trr (by decide +kernel) c3233trl_closed c3233trr_closed
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 15595515217
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83320ff4ffdfff40c133f4cf000c3c303fc3cfd
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0f0c3fff3f83fef0f80fe33f8ffe
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 16875515217
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 18155515217
noncomputable def c3236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff7032
noncomputable def c3236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3236tll c3236tlr
noncomputable def c3236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00c3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffcf0cfc3ff0fcff
noncomputable def c3236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3236trl c3236trr
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3236t⟩
theorem c3236tll_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tll.values = true := by
  decide +kernel
theorem c3236tlr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tlr.values = true := by
  decide +kernel
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3236tll c3236tlr (by decide +kernel) c3236tll_closed c3236tlr_closed
theorem c3236trl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236trl.values = true := by
  decide +kernel
theorem c3236trr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236trr.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3236trl c3236trr (by decide +kernel) c3236trl_closed c3236trr_closed
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 21995515217
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff40c10f04cf000c3c303fc0cfd
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 23275515217
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe3c3f8f03efc0c80332fc0f8f0fdfc3f430f0000c3f0300030403fd
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ffffff80fc30cffc0ffe0fff8f3fe00ff833fefcff8fffe
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 24555515217
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 2798715217
noncomputable def c3240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc3ff0c004cf000c0c30f0c3cf0
noncomputable def c3240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb3fd3ff4cfdc0f40fdc3f43fd
noncomputable def c3240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3240tll c3240tlr
noncomputable def c3240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecffb03e0ccb3323cc80fe
noncomputable def c3240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0f0f3c33f0cccf
noncomputable def c3240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c3240trl c3240trr
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3240t⟩
theorem c3240tll_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tll.values = true := by
  decide +kernel
theorem c3240tlr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tlr.values = true := by
  decide +kernel
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3240tll c3240tlr (by decide +kernel) c3240tll_closed c3240tlr_closed
theorem c3240trl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240trl.values = true := by
  decide +kernel
theorem c3240trr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240trr.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c3240trl c3240trr (by decide +kernel) c3240trl_closed c3240trr_closed
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 4078715217
noncomputable def c3241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323ff70320ff40fdc3f73fd0304ff0ffc0cf000c0c30f3c30c1
noncomputable def c3241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cf303f3c33f0cccf300c3fecff80fe3ccb03ec3f83c3
noncomputable def c3241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3241tl c3241tr
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3241t⟩
theorem c3241tl_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tl.values = true := by
  decide +kernel
theorem c3241tr_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tr.values = true := by
  decide +kernel
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3241tl c3241tr (by decide +kernel) c3241tl_closed c3241tr_closed
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 5358715217
noncomputable def c3242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8ffdc3f43fdcff4032
noncomputable def c3242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3242tll c3242tlr
noncomputable def c3242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c003c3f83fecffb003
noncomputable def c3242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c3242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3242trl c3242trr
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3242t⟩
theorem c3242tll_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tll.values = true := by
  decide +kernel
theorem c3242tlr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tlr.values = true := by
  decide +kernel
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3242tll c3242tlr (by decide +kernel) c3242tll_closed c3242tlr_closed
theorem c3242trl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242trl.values = true := by
  decide +kernel
theorem c3242trr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242trr.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3242trl c3242trr (by decide +kernel) c3242trl_closed c3242trr_closed
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 9198715217
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332300f8c0fd00ff4c03200304c03d000c330300c3c0033d
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f0c33c33c3ccf0c0fc30c30f30c3303f803fecc00c0cc3
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 10478715217
noncomputable def c3244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8ffdc3f43fdcff7032
noncomputable def c3244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3244tll c3244tlr
noncomputable def c3244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fec0f833eccfb0fe
noncomputable def c3244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0f0f3c33f0cccf
noncomputable def c3244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c3244trl c3244trr
noncomputable def c3244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3244tl c3244tr
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3244t⟩
theorem c3244tll_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tll.values = true := by
  decide +kernel
theorem c3244tlr_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tlr.values = true := by
  decide +kernel
theorem c3244tl_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3244tll c3244tlr (by decide +kernel) c3244tll_closed c3244tlr_closed
theorem c3244trl_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244trl.values = true := by
  decide +kernel
theorem c3244trr_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244trr.values = true := by
  decide +kernel
theorem c3244tr_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c3244trl c3244trr (by decide +kernel) c3244trl_closed c3244trr_closed
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3244tl c3244tr (by decide +kernel) c3244tl_closed c3244tr_closed
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 11758715217
noncomputable def c3245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fd0ff403233c0ff000c0c303cc00c1
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0ff80030f0cc0f
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3245t⟩
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tl.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 15598715217
noncomputable def c3246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c0103070c1f3c0ff000c0c3033c3ff0
noncomputable def c3246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c3246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3246tll c3246tlr
noncomputable def c3246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fecffbc03f0f80fe3ccbf3230fb0fe
noncomputable def c3246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3f0ffc330ffcff
noncomputable def c3246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3246trl c3246trr
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3246t⟩
theorem c3246tll_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tll.values = true := by
  decide +kernel
theorem c3246tlr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tlr.values = true := by
  decide +kernel
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3246tll c3246tlr (by decide +kernel) c3246tll_closed c3246tlr_closed
theorem c3246trl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246trl.values = true := by
  decide +kernel
theorem c3246trr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246trr.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3246trl c3246trr (by decide +kernel) c3246trl_closed c3246trr_closed
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 16878715217
noncomputable def c3247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff7032
noncomputable def c3247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3247tll c3247tlr
noncomputable def c3247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c030f0f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c3247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff3f0ffc330ffcff
noncomputable def c3247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3247trl c3247trr
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3247t⟩
theorem c3247tll_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tll.values = true := by
  decide +kernel
theorem c3247tlr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tlr.values = true := by
  decide +kernel
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3247tll c3247tlr (by decide +kernel) c3247tll_closed c3247tlr_closed
theorem c3247trl_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247trl.values = true := by
  decide +kernel
theorem c3247trr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247trr.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3247trl c3247trr (by decide +kernel) c3247trl_closed c3247trr_closed
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 18158715217
noncomputable def c3248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7032
noncomputable def c3248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3248tll c3248tlr
noncomputable def c3248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f3fe03fb0fe0ffbc03
noncomputable def c3248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff30ffc3f33fc3ff
noncomputable def c3248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3248trl c3248trr
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3248t⟩
theorem c3248tll_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tll.values = true := by
  decide +kernel
theorem c3248tlr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tlr.values = true := by
  decide +kernel
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3248tll c3248tlr (by decide +kernel) c3248tll_closed c3248tlr_closed
theorem c3248trl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248trl.values = true := by
  decide +kernel
theorem c3248trr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248trr.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3248trl c3248trr (by decide +kernel) c3248trl_closed c3248trr_closed
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 21998715217
noncomputable def c3249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0fd0ff4ff000c0cf00304332
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3249t⟩
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  decide +kernel
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 23278715217
noncomputable def c3250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83c330fc3fd0cc8ff000c0cf003040fe
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3250t⟩
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  decide +kernel
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 24558715217
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff03f83fd0cc8ff000c0cf003043fe
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 251515237
noncomputable def c3252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3ccc0030c0cc000c030f0cc3c3c0cc
noncomputable def c3252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8c3fdc030403fdc0ff7c3fd
noncomputable def c3252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3252tll c3252tlr
noncomputable def c3252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fe3ffcbfff200ff83ff2c3fc8cff2f3fcb3ff2
noncomputable def c3252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc30ff0f3fc33ff0ccfc3f0ff80fc3c3f0fcfc3
noncomputable def c3252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c3252trl c3252trr
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3252t⟩
theorem c3252tll_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tll.values = true := by
  decide +kernel
theorem c3252tlr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tlr.values = true := by
  decide +kernel
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3252tll c3252tlr (by decide +kernel) c3252tll_closed c3252tlr_closed
theorem c3252trl_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252trl.values = true := by
  decide +kernel
theorem c3252trr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252trr.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c3252trl c3252trr (by decide +kernel) c3252trl_closed c3252trr_closed
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 251515277
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8033200307c0fd00ff4f0ccfc33030f0000c33030fc03033cc
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf0c0fc3f03f803fe3cf0c0ff2f00f8f3f2fc3c833f2fcfc8c0fe
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 251515477
noncomputable def c3254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4cfc00c0cf03fc0ffc
noncomputable def c3254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfef0f80fe33f83fe
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3254t⟩
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  decide +kernel
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 1537915437
noncomputable def c3255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c3255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ffc03070c10ff33fcc3f0cfcf3f0ffc
noncomputable def c3255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3255tll c3255tlr
noncomputable def c3255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cff4ffd33f7cfd0ff7ffd
noncomputable def c3255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcf0cfc3ff0f0cf
noncomputable def c3255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3255trl c3255trr
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3255t⟩
theorem c3255tll_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tll.values = true := by
  decide +kernel
theorem c3255tlr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tlr.values = true := by
  decide +kernel
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3255tll c3255tlr (by decide +kernel) c3255tll_closed c3255tlr_closed
theorem c3255trl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255trl.values = true := by
  decide +kernel
theorem c3255trr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255trr.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3255trl c3255trr (by decide +kernel) c3255trl_closed c3255trr_closed
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 4104315217
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd030403d03f4ff000c0c3033c0001
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c3ce0cc800e03380c3
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 4107515217
noncomputable def c3257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf033833200383ce0ff40c103f4cf000c0c303fc0032
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3257t⟩
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  decide +kernel
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 4110715217
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff4ff000c0c3033c00c1
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00300380ce0f383c3
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 4117115217
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f3830e03383c30cc80c10ff4cf000c03303fc000e
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 4120315217
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00043010304cf000c0c303cc0ff0
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f383c3033c30e00c833200380ce
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 4123515217
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf033833200383ce0ff40c103f4cf000c0c303fc0032
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 4126715217
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f43fd00c8ff000c0c3033c00c1
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c30303383ce000c0c3
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 4136315217
noncomputable def c3263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033c0fe0cc803e0ff83fd30f4cfd300403033c0ff00304ffd
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3263t⟩
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  decide +kernel
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 4139515217
noncomputable def c3264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32cff4ffdfff7c32
noncomputable def c3264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3264tll c3264tlr
noncomputable def c3264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff83fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcf0cfc3ff0f0cf
noncomputable def c3264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3264trl c3264trr
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3264t⟩
theorem c3264tll_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tll.values = true := by
  decide +kernel
theorem c3264tlr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tlr.values = true := by
  decide +kernel
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3264tll c3264tlr (by decide +kernel) c3264tll_closed c3264tlr_closed
theorem c3264trl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264trl.values = true := by
  decide +kernel
theorem c3264trr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264trr.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3264trl c3264trr (by decide +kernel) c3264trl_closed c3264trr_closed
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 4142715217
noncomputable def c3265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3323ccb0320ff73fd3ff4332
noncomputable def c3265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3265tll c3265tlr
noncomputable def c3265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003300f3fe03fb0fe0ff8003
noncomputable def c3265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf3f0cc0f033cccf
noncomputable def c3265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3265trl c3265trr
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3265t⟩
theorem c3265tll_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tll.values = true := by
  decide +kernel
theorem c3265tlr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tlr.values = true := by
  decide +kernel
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3265tll c3265tlr (by decide +kernel) c3265tll_closed c3265tlr_closed
theorem c3265trl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265trl.values = true := by
  decide +kernel
theorem c3265trr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265trr.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3265trl c3265trr (by decide +kernel) c3265trl_closed c3265trr_closed
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 4149115217
noncomputable def c3266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf03f833200f83fe0f04ff00304cf000c00f00fc03fd
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3266t⟩
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  decide +kernel
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 4152315217
noncomputable def c3267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3fe00f80fe0f0c3c10ff4ff000c0cf00304332
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3267t⟩
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  decide +kernel
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 4158715217
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff4ff000c0c3033c00c1
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c300f80fe0ff83c3
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 14337915237
noncomputable def c3269tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccc0030c00c3033330f0000c300300c3c0f0f0
noncomputable def c3269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff403fdc0ff700c10cf3333cc00304c0c1
noncomputable def c3269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c3269tll c3269tlr
noncomputable def c3269trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f333203f0cc332ccff40332c0cc83332
noncomputable def c3269trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ff0ff0f3fc300ffcc3ff
noncomputable def c3269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c3269trl c3269trr
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c3269t⟩
theorem c3269tll_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tll.values = true := by
  decide +kernel
theorem c3269tlr_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tlr.values = true := by
  decide +kernel
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c3269tll c3269tlr (by decide +kernel) c3269tll_closed c3269tlr_closed
theorem c3269trl_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269trl.values = true := by
  decide +kernel
theorem c3269trr_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269trr.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c3269trl c3269trr (by decide +kernel) c3269trl_closed c3269trr_closed
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 15617915217
noncomputable def c3270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43320f0cc3d33f4ff000c0cf003043fd
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3270t⟩
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  decide +kernel
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 16904315217
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fdc3f70c1c0f4cfdc004ff0ffc0cf000c3c30f3c00c1
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff3c33f0c0ff330ccce3f38f320ccb33230383c3
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 16907515217
noncomputable def c3272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8ffdc3f43fdcff4032
noncomputable def c3272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3272tll c3272tlr
noncomputable def c3272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303ff3ce33383ce033800ec038c0ec338fce
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3272t⟩
theorem c3272tll_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tll.values = true := by
  decide +kernel
theorem c3272tlr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tlr.values = true := by
  decide +kernel
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3272tll c3272tlr (by decide +kernel) c3272tll_closed c3272tlr_closed
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  decide +kernel
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 16910715217
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c8332cff4cfd0ff4ffd0304ff0ffc0cf000c3c30f3c30c1
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcfc3c0ff0ff0f0c003c00ccce3cc8c0e3f3b3c3
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 16923515217
noncomputable def c3274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203040fd0ff4cf000c0c303cc0ff0
noncomputable def c3274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f383c303fcf0e0038c0e0c38cce
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3274t⟩
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tl.values = true := by
  decide +kernel
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tr.values = true := by
  decide +kernel
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 16936315217
noncomputable def c3275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230fbcfd0ff7ffdf0040c100c0cf03fc3c3d
noncomputable def c3275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c333fbcfe3ff80ff
noncomputable def c3275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3275tl c3275tr
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3275t⟩
theorem c3275tl_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tl.values = true := by
  decide +kernel
theorem c3275tr_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tr.values = true := by
  decide +kernel
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3275tl c3275tr (by decide +kernel) c3275tl_closed c3275tr_closed
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 16939515217
noncomputable def c3276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff3ffbffef0f8cfef3f83c3
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3276t⟩
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tl.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tr.values = true := by
  decide +kernel
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 16942715217
noncomputable def c3277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eccc8f32fccbc32cff4ffdfff4332
noncomputable def c3277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3277tll c3277tlr
noncomputable def c3277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00fc030f0fffe33fbcfe3ff8003
noncomputable def c3277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff0ffff0fc3f03ffcff
noncomputable def c3277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c3277trl c3277trr
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3277t⟩
theorem c3277tll_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tll.values = true := by
  decide +kernel
theorem c3277tlr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tlr.values = true := by
  decide +kernel
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3277tll c3277tlr (by decide +kernel) c3277tll_closed c3277tlr_closed
theorem c3277trl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277trl.values = true := by
  decide +kernel
theorem c3277trr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277trr.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c3277trl c3277trr (by decide +kernel) c3277trl_closed c3277trr_closed
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 16952315217
noncomputable def c3278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0f0c0fd0ff4ff000c0cf00304332
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3278t⟩
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  decide +kernel
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 16958715217
noncomputable def c3279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f8ffe0f0c3fd0cc8ff000c0cf00304c3e
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3279t⟩
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  decide +kernel
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 23297915237
noncomputable def c3280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3ccc0030c0cc000c030f0cc3c3c0cc
noncomputable def c3280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8c3fdc030403fdc0ff7c3fd
noncomputable def c3280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3280tll c3280tlr
noncomputable def c3280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc33ffcbfff203f0c3ff2c3fc8cff2f3fcb3ff2
noncomputable def c3280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff00fff03ff30ffcffc3f3f0c3fc3cff0fffc3
noncomputable def c3280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c3280trl c3280trr
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3280t⟩
theorem c3280tll_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tll.values = true := by
  decide +kernel
theorem c3280tlr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tlr.values = true := by
  decide +kernel
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3280tll c3280tlr (by decide +kernel) c3280tll_closed c3280tlr_closed
theorem c3280trl_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280trl.values = true := by
  decide +kernel
theorem c3280trr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280trr.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c3280trl c3280trr (by decide +kernel) c3280trl_closed c3280trr_closed
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 705915237
noncomputable def c3281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff703fd00304f3ccfcf3300c10cf30c0ccf033330f0000c030f0c003333cc
noncomputable def c3281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcfc33203fcf0332f0ff4033230ccb0ff3
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3281t⟩
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 2) c3281tl.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 2) c3281tr.values = true := by
  decide +kernel
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 2) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 8385915257
noncomputable def c3282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c30ff0ffc3c0cfcc0cf000c3c300cc3cf0
noncomputable def c3282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1ff330013333ccc3f33301
noncomputable def c3282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3282tll c3282tlr
noncomputable def c3282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ffdfff4c32f3f43fdccf70fd33f73fd
noncomputable def c3282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fff30f3cfcff3cc3f33ccbf3233ccff3
noncomputable def c3282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3282trl c3282trr
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3282t⟩
theorem c3282tll_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tll.values = true := by
  decide +kernel
theorem c3282tlr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tlr.values = true := by
  decide +kernel
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3282tll c3282tlr (by decide +kernel) c3282tll_closed c3282tlr_closed
theorem c3282trl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282trl.values = true := by
  decide +kernel
theorem c3282trr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282trr.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3282trl c3282trr (by decide +kernel) c3282trl_closed c3282trr_closed
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 9665915257
noncomputable def c3283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3fc3ff0f033f3033c3c3000c0c303cc3cf0
noncomputable def c3283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf703dc3073c10cf4301cc07fccf330fccc0040c1
noncomputable def c3283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3283tll c3283tlr
noncomputable def c3283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3323cc8c32fff4032f0c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c3283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cff3ffcfcf303cccf30fcc0cf
noncomputable def c3283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3283trl c3283trr
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3283t⟩
theorem c3283tll_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tll.values = true := by
  decide +kernel
theorem c3283tlr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tlr.values = true := by
  decide +kernel
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3283tll c3283tlr (by decide +kernel) c3283tll_closed c3283tlr_closed
theorem c3283trl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283trl.values = true := by
  decide +kernel
theorem c3283trr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283trr.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3283trl c3283trr (by decide +kernel) c3283trl_closed c3283trr_closed
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 21185915257
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f43c1c0f70013f33fcc0307cccf030ccc0fc0030f0c0cf03fc03cc
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3fcfcf30fcfff30cc8c32f0c83fd33f7cfdcff4cf3
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 22465915257
noncomputable def c3285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fd0307fccc0043c1f333c0c3330cf000c3c303fc0fcc
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3fcfcf30fcfff30cc8c32f0c8ffd0ff73fdfff4cf3
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3285t⟩
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 712315277
noncomputable def c3286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f7c0fdc000400c1c00f4f0ccfc33030f0000c33030cc03033cc
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcc0ff30cfcf33f33cfccc0ce303cc0332300cbc032f003bc0f3
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3286t⟩
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 715515277
noncomputable def c3287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3cccc3c030cc000c030300c3c330cc
noncomputable def c3287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003230ff7c3fd000c803fdc030400fdc03f703fd
noncomputable def c3287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3287tll c3287tlr
noncomputable def c3287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f33033bc0ce00fcf000ec0cc8c332f0cc8c00e
noncomputable def c3287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f0fcc0ff3c3fcfcff3
noncomputable def c3287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c3287trl c3287trr
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3287t⟩
theorem c3287tll_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tll.values = true := by
  decide +kernel
theorem c3287tlr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tlr.values = true := by
  decide +kernel
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3287tll c3287tlr (by decide +kernel) c3287tll_closed c3287tlr_closed
theorem c3287trl_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287trl.values = true := by
  decide +kernel
theorem c3287trr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287trr.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c3287trl c3287trr (by decide +kernel) c3287trl_closed c3287trr_closed
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 725115277
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0cecf3b00e0ff4332cc380c13330fcc33c003030c0f303fc00fd
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 728315277
noncomputable def c3289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04fcc0004c0133c0ff000c0c303cc0ccc
noncomputable def c3289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30ec33b3ce0cc800e03f43fd00cb00e
noncomputable def c3289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3289tl c3289tr
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3289t⟩
theorem c3289tl_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tl.values = true := by
  decide +kernel
theorem c3289tr_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tr.values = true := by
  decide +kernel
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3289tl c3289tr (by decide +kernel) c3289tl_closed c3289tr_closed
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 741115277
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f433cc00304c0fdcc030f0cc000c330300c3c3f0cc
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3ccfccf3f3fcfccc0fe300c80332f00f833f3
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 2) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 2) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 2) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 757115277
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30ccb03ec3f8fcc0304ff000c0cf033303fd
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 760315277
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecff833e0ccb03eccf8fc10304cc1333003033c0ff03f303fd
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 763515277
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3303f8f3f3fcfcc33f200cc8f0f2fc3cbc03e
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 766715277
noncomputable def c3294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c3294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cfccf3f3fcfccf0f300ccbc03e303fbf0f3
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3294t⟩
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tl.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tr.values = true := by
  decide +kernel
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 1985915297
noncomputable def c3295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333000c03330ccf3c0ff000c0c3033c3ff0
noncomputable def c3295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3040fdc3f7fcc0f333cc3f300c1
noncomputable def c3295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3295tll c3295tlr
noncomputable def c3295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fcc80330fcf3323ff7ffd0cc8f32
noncomputable def c3295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfffcc00fc03f0cf
noncomputable def c3295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3295trl c3295trr
noncomputable def c3295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3295tl c3295tr
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3295t⟩
theorem c3295tll_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tll.values = true := by
  decide +kernel
theorem c3295tlr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tlr.values = true := by
  decide +kernel
theorem c3295tl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3295tll c3295tlr (by decide +kernel) c3295tll_closed c3295tlr_closed
theorem c3295trl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295trl.values = true := by
  decide +kernel
theorem c3295trr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295trr.values = true := by
  decide +kernel
theorem c3295tr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3295trl c3295trr (by decide +kernel) c3295trl_closed c3295trr_closed
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3295tl c3295tr (by decide +kernel) c3295tl_closed c3295tr_closed
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 8385915297
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f30ff4332c03c0c13330fcc33c003030c0f303fc00fd
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 10945915297
noncomputable def c3297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c3297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f0cf0f3cf323ff4c320cc83f3
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3297t⟩
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tl.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tr.values = true := by
  decide +kernel
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 16065915297
noncomputable def c3298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff00ff4033203fcc00c1000c030f00cf33303d
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3298t⟩
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 2) c3298t.values = true := by
  decide +kernel
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 21185915297
noncomputable def c3299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0cc83f3c0fcfcc0304ff000c0cf033303fd
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3299t⟩
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  decide +kernel
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 23745915297
noncomputable def c3300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c3300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fffcfcc0ff3f00ffc0333c3cbf0f20cfc8f3f3
noncomputable def c3300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3300tl c3300tr
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3300t⟩
theorem c3300tl_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tl.values = true := by
  decide +kernel
theorem c3300tr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tr.values = true := by
  decide +kernel
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3300tl c3300tr (by decide +kernel) c3300tl_closed c3300tr_closed
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 8385915437
noncomputable def c3301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43320f3fcfd0ff40c13ff3ffc33f4ffd
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3301t⟩
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tl.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tr.values = true := by
  decide +kernel
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 9665915437
noncomputable def c3302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c3302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13ff3ffc0c04cfcf0f0f3cfcf3cfc
noncomputable def c3302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3302tll c3302tlr
noncomputable def c3302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320ff4ffdfff4cfd3cf7f3d03f7cfd
noncomputable def c3302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c3302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3302trl c3302trr
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3302t⟩
theorem c3302tll_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tll.values = true := by
  decide +kernel
theorem c3302tlr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tlr.values = true := by
  decide +kernel
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3302tll c3302tlr (by decide +kernel) c3302tll_closed c3302tlr_closed
theorem c3302trl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302trl.values = true := by
  decide +kernel
theorem c3302trr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302trr.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3302trl c3302trr (by decide +kernel) c3302trl_closed c3302trr_closed
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 21185915437
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffff3f43fd03043c133f4332
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 22465915437
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff3ff7ffd33f7cfd0ff4332
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 5825915457
noncomputable def c3305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc0cfcf3f3cf000c0c3033c0ff0
noncomputable def c3305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff40fd03070c1f0f70fd
noncomputable def c3305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3305tll c3305tlr
noncomputable def c3305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcff320ccb3323cc8033
noncomputable def c3305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c3305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3305trl c3305trr
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3305t⟩
theorem c3305tll_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tll.values = true := by
  decide +kernel
theorem c3305tlr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tlr.values = true := by
  decide +kernel
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3305tll c3305tlr (by decide +kernel) c3305tll_closed c3305tlr_closed
theorem c3305trl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trl.values = true := by
  decide +kernel
theorem c3305trr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trr.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3305trl c3305trr (by decide +kernel) c3305trl_closed c3305trr_closed
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 12225915457
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ffc0307c3d33c0ff000c0c303cc0cfc
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fcc30f333c332f3f43fdfff4033
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 16065915457
noncomputable def c3307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cc83fdfff43f3f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3307t⟩
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  decide +kernel
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 18625915457
noncomputable def c3308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1f0f4cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffff4332f0cccff
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3308t⟩
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  decide +kernel
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 21185915457
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0fffffdf3f43fd3ff4332
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 22465915457
noncomputable def c3310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cc83fdfff43f3f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3310t⟩
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  decide +kernel
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 25025915457
noncomputable def c3311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0cc83fdfff43f3f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3311t⟩
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  decide +kernel
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 715515477
noncomputable def c3312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0c3f330fcfc3f030f0000c03030cc0c330f0
noncomputable def c3312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fdf03f403fdc0ff400fdfcff000c1c030700fd
noncomputable def c3312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c3312tll c3312tlr
noncomputable def c3312trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce3c03bf00e3c33bc332f00c80332c0ccbc00e
noncomputable def c3312trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3c3fcfcff33ffcff3f3c0fcfc3f33cfcc0ff3
noncomputable def c3312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c3312trl c3312trr
noncomputable def c3312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c3312tl c3312tr
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3312t⟩
theorem c3312tll_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tll.values = true := by
  decide +kernel
theorem c3312tlr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tlr.values = true := by
  decide +kernel
theorem c3312tl_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c3312tll c3312tlr (by decide +kernel) c3312tll_closed c3312tlr_closed
theorem c3312trl_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312trl.values = true := by
  decide +kernel
theorem c3312trr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312trr.values = true := by
  decide +kernel
theorem c3312tr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c3312trl c3312trr (by decide +kernel) c3312trl_closed c3312trr_closed
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c3312tl c3312tr (by decide +kernel) c3312tl_closed c3312tr_closed
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 731515477
noncomputable def c3313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc3bcceff3bc0e0cc800e3038f0e
noncomputable def c3313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3313tl c3313tr
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3313t⟩
theorem c3313tl_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tl.values = true := by
  decide +kernel
theorem c3313tr_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tr.values = true := by
  decide +kernel
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3313tl c3313tr (by decide +kernel) c3313tl_closed c3313tr_closed
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 757115477
noncomputable def c3314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30ccbc3ef3f8ffc0304ff000c0cf033f03fd
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3314t⟩
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  decide +kernel
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 763515477
noncomputable def c3315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff833203043fd33f003033c0ff03ff03f2
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3315t⟩
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  decide +kernel
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 8385915497
noncomputable def c3316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c3316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c3316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3316tll c3316tlr
noncomputable def c3316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3333cfffdf3f43fd3ff4332
noncomputable def c3316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ff0f3fcfff3f03fccf
noncomputable def c3316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3316trl c3316trr
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3316t⟩
theorem c3316tll_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tll.values = true := by
  decide +kernel
theorem c3316tlr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tlr.values = true := by
  decide +kernel
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3316tll c3316tlr (by decide +kernel) c3316tll_closed c3316tlr_closed
theorem c3316trl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316trl.values = true := by
  decide +kernel
theorem c3316trr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316trr.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3316trl c3316trr (by decide +kernel) c3316trl_closed c3316trr_closed
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 9665915497
noncomputable def c3317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f033fccf0cc83f303f43fd00cbc0f
noncomputable def c3317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3317tl c3317tr
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3317t⟩
theorem c3317tl_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tl.values = true := by
  decide +kernel
theorem c3317tr_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tr.values = true := by
  decide +kernel
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3317tl c3317tr (by decide +kernel) c3317tl_closed c3317tr_closed
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 16065915497
noncomputable def c3318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff00ff4033203fcc00c1000c030f00cff3f03d
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3318t⟩
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 2) c3318t.values = true := by
  decide +kernel
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 21185915497
noncomputable def c3319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cc83f3f0fcffc0304ff000c0cf033f03fd
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3319t⟩
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  decide +kernel
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 22465915497
noncomputable def c3320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f33ff4332f0fccfd03043c133f003033c0ff03ff03fd
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3320t⟩
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  decide +kernel
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 4619515217
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3ce0fcc00e00c833203383fd03f4cfd3fc003030c0cf00304ffd
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 4622715217
noncomputable def c3322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd3fc0c0100c0c3033c00c1
noncomputable def c3322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c3ce0cc800e0338033
noncomputable def c3322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3322tl c3322tr
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3322t⟩
theorem c3322tl_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tl.values = true := by
  decide +kernel
theorem c3322tr_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tr.values = true := by
  decide +kernel
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3322tl c3322tr (by decide +kernel) c3322tl_closed c3322tr_closed
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 4651515217
noncomputable def c3323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7c32
noncomputable def c3323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3323tll c3323tlr
noncomputable def c3323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe30fbc3e03f8cfe
noncomputable def c3323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c3323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3323trl c3323trr
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3323t⟩
theorem c3323tll_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tll.values = true := by
  decide +kernel
theorem c3323tlr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tlr.values = true := by
  decide +kernel
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3323tll c3323tlr (by decide +kernel) c3323tll_closed c3323tlr_closed
theorem c3323trl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323trl.values = true := by
  decide +kernel
theorem c3323trr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323trr.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3323trl c3323trr (by decide +kernel) c3323trl_closed c3323trr_closed
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 4654715217
noncomputable def c3324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c0103070c1f3c0ff000c0c3033c3ff0
noncomputable def c3324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff70320ccb3fd33f7cfd0ff4ffd
noncomputable def c3324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3324tll c3324tlr
noncomputable def c3324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fecff8c33f0f80fefccb03e30fb0fe
noncomputable def c3324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc0fcfccff3ffccccf
noncomputable def c3324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3324trl c3324trr
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3324t⟩
theorem c3324tll_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tll.values = true := by
  decide +kernel
theorem c3324tlr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tlr.values = true := by
  decide +kernel
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3324tll c3324tlr (by decide +kernel) c3324tll_closed c3324tlr_closed
theorem c3324trl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324trl.values = true := by
  decide +kernel
theorem c3324trr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324trr.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3324trl c3324trr (by decide +kernel) c3324trl_closed c3324trr_closed
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 5899515217
noncomputable def c3325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03040fd33f4ff000c0c3033c0c01
noncomputable def c3325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300c833200383f3
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3325t⟩
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tl.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tr.values = true := by
  decide +kernel
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 5931515217
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c133f4ff000c3c3033c0c01
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03330c833200f83f3
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 14849915237
noncomputable def c3327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000cc030ff000c0cf0f3c3ff0
noncomputable def c3327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307fcc03073cc3333ccc0f30fcc
noncomputable def c3327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c3327tll c3327tlr
noncomputable def c3327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8ffdf3f43fdcff7ffd
noncomputable def c3327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c3327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3327trl c3327trr
noncomputable def c3327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3327tl c3327tr
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3327t⟩
theorem c3327tll_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tll.values = true := by
  decide +kernel
theorem c3327tlr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tlr.values = true := by
  decide +kernel
theorem c3327tl_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c3327tll c3327tlr (by decide +kernel) c3327tll_closed c3327tlr_closed
theorem c3327trl_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327trl.values = true := by
  decide +kernel
theorem c3327trr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327trr.values = true := by
  decide +kernel
theorem c3327tr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3327trl c3327trr (by decide +kernel) c3327trl_closed c3327trr_closed
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3327tl c3327tr (by decide +kernel) c3327tl_closed c3327tr_closed
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 17419515217
noncomputable def c3328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff40320ccb3fd33f7cfd0ff4ffd
noncomputable def c3328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3328tll c3328tlr
noncomputable def c3328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380cefcc800ec03b0ce
noncomputable def c3328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3ff383f3cfcfff3
noncomputable def c3328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3328trl c3328trr
noncomputable def c3328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3328tl c3328tr
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3328t⟩
theorem c3328tll_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tll.values = true := by
  decide +kernel
theorem c3328tlr_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tlr.values = true := by
  decide +kernel
theorem c3328tl_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3328tll c3328tlr (by decide +kernel) c3328tll_closed c3328tlr_closed
theorem c3328trl_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328trl.values = true := by
  decide +kernel
theorem c3328trr_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328trr.values = true := by
  decide +kernel
theorem c3328tr_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3328trl c3328trr (by decide +kernel) c3328trl_closed c3328trr_closed
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3328tl c3328tr (by decide +kernel) c3328tl_closed c3328tr_closed
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 17422715217
noncomputable def c3329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c3c3033c0ff0
noncomputable def c3329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230c8332ccc8ffdf3f43fdcff7ffd
noncomputable def c3329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3329tll c3329tlr
noncomputable def c3329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f3bfce00cccce003b00e303bcce
noncomputable def c3329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff03fcfccff3ffcf0ff
noncomputable def c3329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3329trl c3329trr
noncomputable def c3329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3329tl c3329tr
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3329t⟩
theorem c3329tll_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tll.values = true := by
  decide +kernel
theorem c3329tlr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tlr.values = true := by
  decide +kernel
theorem c3329tl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3329tll c3329tlr (by decide +kernel) c3329tll_closed c3329tlr_closed
theorem c3329trl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329trl.values = true := by
  decide +kernel
theorem c3329trr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329trr.values = true := by
  decide +kernel
theorem c3329tr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3329trl c3329trr (by decide +kernel) c3329trl_closed c3329trr_closed
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3329tl c3329tr (by decide +kernel) c3329tl_closed c3329tr_closed
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 17451515217
noncomputable def c3330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcfd0ff4ffd3fc00c100c3c3033c0cfd
noncomputable def c3330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c3330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3330tl c3330tr
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3330t⟩
theorem c3330tl_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tl.values = true := by
  decide +kernel
theorem c3330tr_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tr.values = true := by
  decide +kernel
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3330tl c3330tr (by decide +kernel) c3330tl_closed c3330tr_closed
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 17454715217
noncomputable def c3331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332f3f43fd3ff7c010304cf000c3c303fc0cfd
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0ffcff0fffffef0cfcfef0f8cfe3ff83f3
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3331t⟩
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 18699515217
noncomputable def c3332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc3c010307cf000c0c3033c0ff0
noncomputable def c3332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c3332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3332tll c3332tlr
noncomputable def c3332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc330fccc0eccc8f32fccbc0e
noncomputable def c3332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcffffcfc3f33fc3ff
noncomputable def c3332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3332trl c3332trr
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3332t⟩
theorem c3332tll_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tll.values = true := by
  decide +kernel
theorem c3332tlr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tlr.values = true := by
  decide +kernel
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3332tll c3332tlr (by decide +kernel) c3332tll_closed c3332tlr_closed
theorem c3332trl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332trl.values = true := by
  decide +kernel
theorem c3332trr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332trr.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3332trl c3332trr (by decide +kernel) c3332trl_closed c3332trr_closed
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 18731515217
noncomputable def c3333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8cfdf3f43fd3fc3c0100c3c3033c00c1
noncomputable def c3333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f30fbc3ef0cccff
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3333t⟩
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tl.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tr.values = true := by
  decide +kernel
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 23809915237
noncomputable def c3334tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xefe0073a5c3f28000d531fca000354c01f801ce9700038003990000000006028a50000180e514000143394780039b0
noncomputable def c3334tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fca0073cbd000001cf27794500036293f2801cf2f5ef78e77e6c000e39df9b00778e77e6c3bde39df9b00000003201
noncomputable def c3334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129767381596) c3334tll c3334tlr
noncomputable def c3334trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef7cefb7f27f2801b1ea8003cefb7f201df3bedfc80004efb3823f2201cef95fc88073be500000190e08fca006c7aa
noncomputable def c3334trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bf839e634c07e0e798d33bf839e634cefe0e77dc7000039e520c0000e77da701f839df71defe0e77dc7
noncomputable def c3334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128104896498) c3334trl c3334trr
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208433637) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cee01cc0018000), (unpackWindows 11 3 5 0xf7f0efe00fc7f287e51ef79def01dfca280038000), c3334t⟩
theorem c3334tll_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tll.values = true := by
  decide +kernel
theorem c3334tlr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tlr.values = true := by
  decide +kernel
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129767381596) c3334tll c3334tlr (by decide +kernel) c3334tll_closed c3334tlr_closed
theorem c3334trl_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334trl.values = true := by
  decide +kernel
theorem c3334trr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334trr.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128104896498) c3334trl c3334trr (by decide +kernel) c3334trl_closed c3334trr_closed
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208433637) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 837115237
noncomputable def c3335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb033230ff403fdc0ff7c3fd00304c0ccf033330f0000c030f0c003300c1
noncomputable def c3335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3ce03fcf33cef0cc833ce3cf3b0ff3
noncomputable def c3335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c3335tl c3335tr
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3335t⟩
theorem c3335tl_closed : every (GhostNGram.checkLocal c3335M c3335S 2) c3335tl.values = true := by
  decide +kernel
theorem c3335tr_closed : every (GhostNGram.checkLocal c3335M c3335S 2) c3335tr.values = true := by
  decide +kernel
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 2) c3335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c3335tl c3335tr (by decide +kernel) c3335tl_closed c3335tr_closed
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 837115277
noncomputable def c3336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc8c332f0ff703fd30ff40332c0307c0cc0030730f0000c030f03033003fd
noncomputable def c3336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3ce03fcf33cec003833ce3cf3b0ff3
noncomputable def c3336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c3336tl c3336tr
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3336t⟩
theorem c3336tl_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336tl.values = true := by
  decide +kernel
theorem c3336tr_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336tr.values = true := by
  decide +kernel
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c3336tl c3336tr (by decide +kernel) c3336tl_closed c3336tr_closed
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 837115337
noncomputable def c3337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f383fd03040fd0ccb0ccc03330c33c003030c0f303fc33cc
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3337t⟩
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  decide +kernel
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 837115357
noncomputable def c3338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3330cc330ff000c033033c300c
noncomputable def c3338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383323c040c10ff400e
noncomputable def c3338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c3338tl c3338tr
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3338t⟩
theorem c3338tl_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tl.values = true := by
  decide +kernel
theorem c3338tr_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tr.values = true := by
  decide +kernel
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c3338tl c3338tr (by decide +kernel) c3338tl_closed c3338tr_closed
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 837115537
noncomputable def c3339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff4332333b0fccff0ff000c0cf0c0f00c1
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3339t⟩
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  decide +kernel
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 837115557
noncomputable def c3340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0f30fccff03f000c00f033c0ff0
noncomputable def c3340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383320f04fc10ff430e
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3340t⟩
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tl.values = true := by
  decide +kernel
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tr.values = true := by
  decide +kernel
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 837115577
noncomputable def c3341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fcf3f303c00c0cf03fc3c3c
noncomputable def c3341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f38cf203043fd0cc8ff2
noncomputable def c3341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3341tl c3341tr
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3341t⟩
theorem c3341tl_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tl.values = true := by
  decide +kernel
theorem c3341tr_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tr.values = true := by
  decide +kernel
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3341tl c3341tr (by decide +kernel) c3341tl_closed c3341tr_closed
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 837115597
noncomputable def c3342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f07cc10f040c1c3f33fc3304ff00fc33f0c3c0030c0c00f033c303c
noncomputable def c3342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333ccfceff3bcf33338f0efc3bc0e0ff43320c3bcce
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3342t⟩
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tl.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tr.values = true := by
  decide +kernel
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 5960315217
noncomputable def c3343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c1f3c0ff000c3c3033c3ff0
noncomputable def c3343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c8332cff4ffd33f7cfd0ff7ffd
noncomputable def c3343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3343tll c3343tlr
noncomputable def c3343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03333cfcf3f338fcefccbc0e333bfce
noncomputable def c3343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3fcfff3003f0cf
noncomputable def c3343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3343trl c3343trr
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3343t⟩
theorem c3343tll_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tll.values = true := by
  decide +kernel
theorem c3343tlr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tlr.values = true := by
  decide +kernel
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3343tll c3343tlr (by decide +kernel) c3343tll_closed c3343tlr_closed
theorem c3343trl_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343trl.values = true := by
  decide +kernel
theorem c3343trr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343trr.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3343trl c3343trr (by decide +kernel) c3343trl_closed c3343trr_closed
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 18760315217
noncomputable def c3344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bc320ccb3fdf3f43fd30cb0fd030703d3fc0030f0c0cf0c004cfd
noncomputable def c3344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3cffcef338fcef0ccff3
noncomputable def c3344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3344tl c3344tr
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3344t⟩
theorem c3344tl_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344tl.values = true := by
  decide +kernel
theorem c3344tr_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344tr.values = true := by
  decide +kernel
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3344tl c3344tr (by decide +kernel) c3344tl_closed c3344tr_closed
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 23880315217
noncomputable def c3345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdf00f4c0fdf03f7c001000c3f0300c3c000c1
noncomputable def c3345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce00ccbf00e3c338f03200ff4c3fdf0ff7f032
noncomputable def c3345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3345tll c3345tlr
noncomputable def c3345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3fff38f0f3fc3cc3fce3cf3bf3ce03f38ffce
noncomputable def c3345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcfff3fcfcc0ff30ffcffff3
noncomputable def c3345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c3345trl c3345trr
noncomputable def c3345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3345tl c3345tr
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3345t⟩
theorem c3345tll_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tll.values = true := by
  decide +kernel
theorem c3345tlr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tlr.values = true := by
  decide +kernel
theorem c3345tl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3345tll c3345tlr (by decide +kernel) c3345tll_closed c3345tlr_closed
theorem c3345trl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trl.values = true := by
  decide +kernel
theorem c3345trr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trr.values = true := by
  decide +kernel
theorem c3345tr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c3345trl c3345trr (by decide +kernel) c3345trl_closed c3345trr_closed
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3345tl c3345tr (by decide +kernel) c3345tl_closed c3345tr_closed
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 843515217
noncomputable def c3346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ff400fdc03f403fdcc3c000c1000c030300c3c300c1
noncomputable def c3346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e30ccbc332c00380332f0ff40032c00cb0332
noncomputable def c3346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3346tll c3346tlr
noncomputable def c3346trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f33cf3bf3ce00fcc33cef033830cecc33b33ce
noncomputable def c3346trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f0fcc0ff3c3fcfcff3
noncomputable def c3346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c3346trl c3346trr
noncomputable def c3346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3346tl c3346tr
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3346t⟩
theorem c3346tll_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tll.values = true := by
  decide +kernel
theorem c3346tlr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tlr.values = true := by
  decide +kernel
theorem c3346tl_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3346tll c3346tlr (by decide +kernel) c3346tll_closed c3346tlr_closed
theorem c3346trl_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346trl.values = true := by
  decide +kernel
theorem c3346trr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346trr.values = true := by
  decide +kernel
theorem c3346tr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c3346trl c3346trr (by decide +kernel) c3346trl_closed c3346trr_closed
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3346tl c3346tr (by decide +kernel) c3346tl_closed c3346tr_closed
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 3406715217
noncomputable def c3347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7ff000040c133c3cf000c0c30f0c0ff0
noncomputable def c3347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c3347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3347tll c3347tlr
noncomputable def c3347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfceff3b0333038cceccc8f32fccbcce
noncomputable def c3347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffcf00f0fcf3f33fcf0cf
noncomputable def c3347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3347trl c3347trr
noncomputable def c3347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3347tl c3347tr
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3347t⟩
theorem c3347tll_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tll.values = true := by
  decide +kernel
theorem c3347tlr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tlr.values = true := by
  decide +kernel
theorem c3347tl_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3347tll c3347tlr (by decide +kernel) c3347tll_closed c3347tlr_closed
theorem c3347trl_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347trl.values = true := by
  decide +kernel
theorem c3347trr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347trr.values = true := by
  decide +kernel
theorem c3347tr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3347trl c3347trr (by decide +kernel) c3347trl_closed c3347trr_closed
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3347tl c3347tr (by decide +kernel) c3347tl_closed c3347tr_closed
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 4686715217
noncomputable def c3348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3323ff7ffdf3f43fdcff4032
noncomputable def c3348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3348tll c3348tlr
noncomputable def c3348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcf3ce3f3bfce333bcce00380cec3383ce
noncomputable def c3348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc03c0cf3fcfff3003f0cf
noncomputable def c3348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3348trl c3348trr
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3348t⟩
theorem c3348tll_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tll.values = true := by
  decide +kernel
theorem c3348tlr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tlr.values = true := by
  decide +kernel
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3348tll c3348tlr (by decide +kernel) c3348tll_closed c3348tlr_closed
theorem c3348trl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trl.values = true := by
  decide +kernel
theorem c3348trr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trr.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3348trl c3348trr (by decide +kernel) c3348trl_closed c3348trr_closed
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3349M : Machine 4 := unpackMachine4 5966715217
noncomputable def c3349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff4c32
noncomputable def c3349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3349tll c3349tlr
noncomputable def c3349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcffce333bcce3f38033
noncomputable def c3349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c3349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3349trl c3349trr
noncomputable def c3349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3349tl c3349tr
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3349t⟩
theorem c3349tll_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tll.values = true := by
  decide +kernel
theorem c3349tlr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tlr.values = true := by
  decide +kernel
theorem c3349tl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3349tll c3349tlr (by decide +kernel) c3349tll_closed c3349tlr_closed
theorem c3349trl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349trl.values = true := by
  decide +kernel
theorem c3349trr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349trr.values = true := by
  decide +kernel
theorem c3349tr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3349trl c3349trr (by decide +kernel) c3349trl_closed c3349trr_closed
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3349tl c3349tr (by decide +kernel) c3349tl_closed c3349tr_closed
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 8526715217
noncomputable def c3350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f33338fcec03c3fd03040fd33c003030c0f303fc0332
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3350t⟩
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  decide +kernel
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 11086715217
noncomputable def c3351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40c133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c3351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f0cf0f3cfce0cc8f3233383f3
noncomputable def c3351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3351tl c3351tr
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3351t⟩
theorem c3351tl_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tl.values = true := by
  decide +kernel
theorem c3351tr_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tr.values = true := by
  decide +kernel
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3351tl c3351tr (by decide +kernel) c3351tl_closed c3351tr_closed
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 16206715217
noncomputable def c3352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c3c3033c0ff0
noncomputable def c3352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff4c320ccb3fd33f7cfd0ff4ffd
noncomputable def c3352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3352tll c3352tlr
noncomputable def c3352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3bfce00ccccefcc800ec03bcce
noncomputable def c3352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0ff3fcfff3c0ff0ff
noncomputable def c3352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3352trl c3352trr
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3352t⟩
theorem c3352tll_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tll.values = true := by
  decide +kernel
theorem c3352tlr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tlr.values = true := by
  decide +kernel
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3352tll c3352tlr (by decide +kernel) c3352tll_closed c3352tlr_closed
theorem c3352trl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352trl.values = true := by
  decide +kernel
theorem c3352trr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352trr.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3352trl c3352trr (by decide +kernel) c3352trl_closed c3352trr_closed
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 17486715217
noncomputable def c3353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c3c3033c0ff0
noncomputable def c3353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8c320cc8ffdf3f43fdcff7ffd
noncomputable def c3353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3353tll c3353tlr
noncomputable def c3353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcec0cfccefcc8c0e3338fce
noncomputable def c3353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3fcfff3c0fc3ff
noncomputable def c3353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3353trl c3353trr
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3353t⟩
theorem c3353tll_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tll.values = true := by
  decide +kernel
theorem c3353tlr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tlr.values = true := by
  decide +kernel
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3353tll c3353tlr (by decide +kernel) c3353tll_closed c3353tlr_closed
theorem c3353trl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353trl.values = true := by
  decide +kernel
theorem c3353trr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353trr.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3353trl c3353trr (by decide +kernel) c3353trl_closed c3353trr_closed
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 18766715217
noncomputable def c3354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7c32
noncomputable def c3354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3354tll c3354tlr
noncomputable def c3354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc33f338fceff3bc33
noncomputable def c3354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30ffc3fc3ffcff
noncomputable def c3354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c3354trl c3354trr
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3354t⟩
theorem c3354tll_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tll.values = true := by
  decide +kernel
theorem c3354tlr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tlr.values = true := by
  decide +kernel
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3354tll c3354tlr (by decide +kernel) c3354tll_closed c3354tlr_closed
theorem c3354trl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354trl.values = true := by
  decide +kernel
theorem c3354trr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354trr.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c3354trl c3354trr (by decide +kernel) c3354trl_closed c3354trr_closed
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 21326715217
noncomputable def c3355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0cc8ff000c0cf00304cce
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3355t⟩
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  decide +kernel
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 22606715217
noncomputable def c3356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f040c1c304cc1f3c0ff000c3c3033c3ff0
noncomputable def c3356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8ffdfff4c32f3f43fd3f07fc133f73fd
noncomputable def c3356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c3356tll c3356tlr
noncomputable def c3356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0ccccef338fcecc38f0efcc8c0e0c3bf0e
noncomputable def c3356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff3fcfff3c3cc3f3cfcf03f
noncomputable def c3356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3356trl c3356trr
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3356t⟩
theorem c3356tll_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tll.values = true := by
  decide +kernel
theorem c3356tlr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tlr.values = true := by
  decide +kernel
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c3356tll c3356tlr (by decide +kernel) c3356tll_closed c3356tlr_closed
theorem c3356trl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356trl.values = true := by
  decide +kernel
theorem c3356trr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356trr.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3356trl c3356trr (by decide +kernel) c3356trl_closed c3356trr_closed
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 25166715217
noncomputable def c3357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff4c32
noncomputable def c3357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3357tll c3357tlr
noncomputable def c3357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cccf3f3ccfcef038ccef33bfce
noncomputable def c3357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3fcfff3c0fc3ff
noncomputable def c3357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3357trl c3357trr
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3357t⟩
theorem c3357tll_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tll.values = true := by
  decide +kernel
theorem c3357tlr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tlr.values = true := by
  decide +kernel
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3357tll c3357tlr (by decide +kernel) c3357tll_closed c3357tlr_closed
theorem c3357trl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357trl.values = true := by
  decide +kernel
theorem c3357trr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357trr.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3357trl c3357trr (by decide +kernel) c3357trl_closed c3357trr_closed
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 853115277
noncomputable def c3358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f4c0fd0c333330c03c3000c100c30300ccc0333030000c030300c3c0330c
noncomputable def c3358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f303fcc03f33c33833ce0cfcc03f23003800f2300c80332303c830ce
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3358t⟩
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tl.values = true := by
  decide +kernel
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tr.values = true := by
  decide +kernel
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 5982715217
noncomputable def c3359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f43fd30c8ff000c3c3033c00c1
noncomputable def c3359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0f33338fce00cc3f3
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3359t⟩
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tl.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tr.values = true := by
  decide +kernel
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 16222715217
noncomputable def c3360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc133f7ff00304cc133c3cf000c3c30fcc0ff0
noncomputable def c3360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ffcfce00cc3f33cc830e3ff4c320cc8cce
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3360t⟩
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tl.values = true := by
  decide +kernel
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tr.values = true := by
  decide +kernel
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 18782715217
noncomputable def c3361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcef338fcef03bc320cc8ccef3f40c133f4cf000c3c303fc03fd
noncomputable def c3361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcf3ffcffcfff0ffff330fc3f333cfcf33fcc33f
noncomputable def c3361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3361tl c3361tr
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3361t⟩
theorem c3361tl_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tl.values = true := by
  decide +kernel
theorem c3361tr_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tr.values = true := by
  decide +kernel
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3361tl c3361tr (by decide +kernel) c3361tl_closed c3361tr_closed
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 869115277
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcff0fe00ccbc03e0cff803fd00307c0fdfc0300030cc0c030f03c333c032
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 869115337
noncomputable def c3363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe3ff83fdff300c10ccbf0cf030f0c003003033c0ff03033ccc
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3363t⟩
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  decide +kernel
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 869115537
noncomputable def c3364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c0cf00fc3c3c
noncomputable def c3364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff83fdfff00c10f04332
noncomputable def c3364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3364tl c3364tr
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364tl_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tl.values = true := by
  decide +kernel
theorem c3364tr_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tr.values = true := by
  decide +kernel
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3364tl c3364tr (by decide +kernel) c3364tl_closed c3364tr_closed
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 869115577
noncomputable def c3365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30ff433233fbcfcfff0ff000c0cf0f0f00c1
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  decide +kernel
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 5992315217
noncomputable def c3366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dffc00c1c307cf000c3c3033c0ff0
noncomputable def c3366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230c8332ccc8ffdf3f43fdcff7ffd
noncomputable def c3366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3366tll c3366tlr
noncomputable def c3366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfffe33fbcfe3ff8033
noncomputable def c3366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c3366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3366trl c3366trr
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3366t⟩
theorem c3366tll_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tll.values = true := by
  decide +kernel
theorem c3366tlr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tlr.values = true := by
  decide +kernel
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3366tll c3366tlr (by decide +kernel) c3366tll_closed c3366tlr_closed
theorem c3366trl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366trl.values = true := by
  decide +kernel
theorem c3366trr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366trr.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3366trl c3366trr (by decide +kernel) c3366trl_closed c3366trr_closed
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 18792315217
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0c8cfdf3f43fd3fc00c100c3c3033c3c3d
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 3435515217
noncomputable def c3368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff7c3233f7cfd0ff40c103f4cf000c3c303fc30fd
noncomputable def c3368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cff3ffcc3cf3ffbffef0f8cfef3f83f3
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3368t⟩
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  decide +kernel
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 4715515217
noncomputable def c3369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7c32
noncomputable def c3369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3369tll c3369tlr
noncomputable def c3369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe30fbc3e03f8cfe
noncomputable def c3369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c3369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3369trl c3369trr
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3369t⟩
theorem c3369tll_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tll.values = true := by
  decide +kernel
theorem c3369tlr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tlr.values = true := by
  decide +kernel
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3369tll c3369tlr (by decide +kernel) c3369tll_closed c3369tlr_closed
theorem c3369trl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369trl.values = true := by
  decide +kernel
theorem c3369trr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369trr.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3369trl c3369trr (by decide +kernel) c3369trl_closed c3369trr_closed
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 5995515217
noncomputable def c3370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccbffd0ff73fd3ff4c32
noncomputable def c3370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3370tll c3370tlr
noncomputable def c3370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fff80330fcfcfefccbc3e33f8ffe
noncomputable def c3370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcc00f033c3cf
noncomputable def c3370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3370trl c3370trr
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3370t⟩
theorem c3370tll_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tll.values = true := by
  decide +kernel
theorem c3370tlr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tlr.values = true := by
  decide +kernel
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3370tll c3370tlr (by decide +kernel) c3370tll_closed c3370tlr_closed
theorem c3370trl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370trl.values = true := by
  decide +kernel
theorem c3370trr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370trr.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3370trl c3370trr (by decide +kernel) c3370trl_closed c3370trr_closed
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 16235515217
noncomputable def c3371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd3fc00c100c3c3033c0cfd
noncomputable def c3371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffff3f8ffe0ccbc3e33fbffe
noncomputable def c3371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3371tl c3371tr
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3371t⟩
theorem c3371tl_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tl.values = true := by
  decide +kernel
theorem c3371tr_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tr.values = true := by
  decide +kernel
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3371tl c3371tr (by decide +kernel) c3371tl_closed c3371tr_closed
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 17515515217
noncomputable def c3372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd0ff4ff000c3c3033c00c1
noncomputable def c3372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c3372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3372tl c3372tr
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3372t⟩
theorem c3372tl_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tl.values = true := by
  decide +kernel
theorem c3372tr_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tr.values = true := by
  decide +kernel
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3372tl c3372tr (by decide +kernel) c3372tl_closed c3372tr_closed
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 18795515217
noncomputable def c3373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332f0fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3373t⟩
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tl.values = true := by
  decide +kernel
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tr.values = true := by
  decide +kernel
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 22635515217
noncomputable def c3374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd3fc00c100c3c3033c03c1
noncomputable def c3374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffff3f8ffe0ccbc3e33fbffe
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3374t⟩
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tl.values = true := by
  decide +kernel
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tr.values = true := by
  decide +kernel
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 23915515217
noncomputable def c3375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e3c3f803fdfc0c8033200304f0fd000c3f0300c3c3f0fd
noncomputable def c3375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffffffe03fcc33ff03ff83ffe0cff8f3fefcff8fffe
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3375t⟩
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tl.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tr.values = true := by
  decide +kernel
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 25195515217
noncomputable def c3376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd0ff4ff000c3c3033c00c1
noncomputable def c3376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3376t⟩
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tl.values = true := by
  decide +kernel
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tr.values = true := by
  decide +kernel
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 3438715217
noncomputable def c3377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8c32f0c83fd33f7cfdcff40fd030703d3fc0030f0c0cf0c0070fd
noncomputable def c3377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333ccffe33fbcfefff83f3
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3377t⟩
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tl.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tr.values = true := by
  decide +kernel
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 4718715217
noncomputable def c3378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff7032
noncomputable def c3378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3378tll c3378tlr
noncomputable def c3378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330fcf3fe3ffbffe33fbcfec0f80fec3f83fe
noncomputable def c3378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff03cccf3fcfff3303fccf
noncomputable def c3378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3378trl c3378trr
noncomputable def c3378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3378tl c3378tr
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3378t⟩
theorem c3378tll_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tll.values = true := by
  decide +kernel
theorem c3378tlr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tlr.values = true := by
  decide +kernel
theorem c3378tl_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3378tll c3378tlr (by decide +kernel) c3378tll_closed c3378tlr_closed
theorem c3378trl_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378trl.values = true := by
  decide +kernel
theorem c3378trr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378trr.values = true := by
  decide +kernel
theorem c3378tr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3378trl c3378trr (by decide +kernel) c3378trl_closed c3378trr_closed
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3378tl c3378tr (by decide +kernel) c3378tl_closed c3378tr_closed
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 5998715217
noncomputable def c3379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff4c32
noncomputable def c3379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3379tll c3379tlr
noncomputable def c3379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033f3f8ffefffb033
noncomputable def c3379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f0cfc03fc0f033fccf
noncomputable def c3379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3379trl c3379trr
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3379t⟩
theorem c3379tll_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tll.values = true := by
  decide +kernel
theorem c3379tlr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tlr.values = true := by
  decide +kernel
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3379tll c3379tlr (by decide +kernel) c3379tll_closed c3379tlr_closed
theorem c3379trl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trl.values = true := by
  decide +kernel
theorem c3379trr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trr.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3379trl c3379trr (by decide +kernel) c3379trl_closed c3379trr_closed
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 9838715217
noncomputable def c3380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c130f4f3d33c0ff000c0c303cc0301
noncomputable def c3380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f033fccf3ff83f300c833233fbc0f
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3380t⟩
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tl.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tr.values = true := by
  decide +kernel
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 11118715217
noncomputable def c3381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e30fbc320ccbc3ef3f40c133f4cf000c3c303fc03fd
noncomputable def c3381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fff3f03c3cf0fcccf3f3cfffef3f8ffef0ccff3
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3381t⟩
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tl.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tr.values = true := by
  decide +kernel
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 16238715217
noncomputable def c3382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf0c83fd33f7cfd3ff7c010304cf000c3c303fc3c3d
noncomputable def c3382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fcccfe30fbc3e3ffbc3f
noncomputable def c3382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3382tl c3382tr
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3382t⟩
theorem c3382tl_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tl.values = true := by
  decide +kernel
theorem c3382tr_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tr.values = true := by
  decide +kernel
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3382tl c3382tr (by decide +kernel) c3382tl_closed c3382tr_closed
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 17518715217
noncomputable def c3383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332f0fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f3f3f8ffefffbc3f
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3383t⟩
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tl.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 18798715217
noncomputable def c3384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3384t⟩
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tl.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tr.values = true := by
  decide +kernel
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 22638715217
noncomputable def c3385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f333f8ffef0fcffd33f43fd030403033c0ff00f04332
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  decide +kernel
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 23918715217
noncomputable def c3386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ff83f3f0fc3fd0cc8ff000c0cf00304cfe
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3386t⟩
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  decide +kernel
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 25198715217
noncomputable def c3387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff33f83fd0cc8ff000c0cf00304ffe
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3387t⟩
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  decide +kernel
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 891515237
noncomputable def c3388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ccf0f3033ccc0f33c0cc00f30c3ccc0333000c0033330f0000c030f000030c0cc
noncomputable def c3388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fdc0ff4c3fdc0307ffcc0030403fdcff33cfcc0ff330fccfcf300fcc33f30ffcc
noncomputable def c3388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c3388tll c3388tlr
noncomputable def c3388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3feccff8f3fefffcb3ff23ffc833fef3fcb0ff233fcbc332c0cc8c33203fc83ff2
noncomputable def c3388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3ffffb3ffe3fffbcffec3ff8cffe0fff80ff3
noncomputable def c3388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3388trl c3388trr
noncomputable def c3388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3388tl c3388tr
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3388t⟩
theorem c3388tll_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tll.values = true := by
  decide +kernel
theorem c3388tlr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tlr.values = true := by
  decide +kernel
theorem c3388tl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c3388tll c3388tlr (by decide +kernel) c3388tll_closed c3388tlr_closed
theorem c3388trl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388trl.values = true := by
  decide +kernel
theorem c3388trr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388trr.values = true := by
  decide +kernel
theorem c3388tr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3388trl c3388trr (by decide +kernel) c3388trl_closed c3388trr_closed
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3388tl c3388tr (by decide +kernel) c3388tl_closed c3388tr_closed
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 891515257
noncomputable def c3389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dc3f43fd3330fcc00c0cf03fc00c1
noncomputable def c3389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffe33cc3f3f3f83fe0fcbc3e33f8ffe
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tl.values = true := by
  decide +kernel
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tr.values = true := by
  decide +kernel
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 891515277
noncomputable def c3390tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc3ff3033cc3cf33f3ccfc030f0cc000c330300c3c3f0cc
noncomputable def c3390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcbf0f20cfc8f3f2f00c8033200307c0fd00ff4f0f2
noncomputable def c3390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c3390tll c3390tlr
noncomputable def c3390trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf0fe30ffbc3fef00f8c0fe0ffc8fff2fffcbc0fe
noncomputable def c3390trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcffffe3cfcff3f3f3ff83ffefcff80ffe33ff8fffe
noncomputable def c3390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c3390trl c3390trr
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3390t⟩
theorem c3390tll_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tll.values = true := by
  decide +kernel
theorem c3390tlr_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tlr.values = true := by
  decide +kernel
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c3390tll c3390tlr (by decide +kernel) c3390tll_closed c3390tlr_closed
theorem c3390trl_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390trl.values = true := by
  decide +kernel
theorem c3390trr_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390trr.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c3390trl c3390trr (by decide +kernel) c3390trl_closed c3390trr_closed
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 891515477
noncomputable def c3391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff833203043fd33f003033c0ff03ff03f2
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  decide +kernel
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 6014715217
noncomputable def c3392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03333f8ffe0fccc3233f43fd3fc0030f0c0cf00304332
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  decide +kernel
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 18814715217
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 2177915237
noncomputable def c3394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3043fdcf330cc0f300c1c033ff00033cf000c0cf03fc00cc
noncomputable def c3394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fff3333c3cfcfcff320fcf332fff43323cc8ff3
noncomputable def c3394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3394tl c3394tr
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3394t⟩
theorem c3394tl_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tl.values = true := by
  decide +kernel
theorem c3394tr_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tr.values = true := by
  decide +kernel
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3394tl c3394tr (by decide +kernel) c3394tl_closed c3394tr_closed
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 2177915297
noncomputable def c3395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc003300c0330ff000c0cf0f3c3ff0
noncomputable def c3395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff43fdcf300c1c3073fd
noncomputable def c3395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3395tll c3395tlr
noncomputable def c3395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccc333ccbf3200cfc33
noncomputable def c3395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf003c0cf333c3cf
noncomputable def c3395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3395trl c3395trr
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3395t⟩
theorem c3395tll_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tll.values = true := by
  decide +kernel
theorem c3395tlr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tlr.values = true := by
  decide +kernel
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3395tll c3395tlr (by decide +kernel) c3395tll_closed c3395tlr_closed
theorem c3395trl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395trl.values = true := by
  decide +kernel
theorem c3395trr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395trr.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3395trl c3395trr (by decide +kernel) c3395trl_closed c3395trr_closed
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 2177915337
noncomputable def c3396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c3fd03040fd0ccb0ccc03330c33c003030c0f303fc33cc
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  decide +kernel
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 2177915377
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf3300c03330ccf3c0ff000c3c3033c3ff0
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3333c3cf30c833233f43fd3ff4f32
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 2177915437
noncomputable def c3398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c3398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ffc03070c10ff33fcc3f0cfcf3f0ffc
noncomputable def c3398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3398tll c3398tlr
noncomputable def c3398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cff4ffd33f7cfd0ff7ffd
noncomputable def c3398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c3398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3398trl c3398trr
noncomputable def c3398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3398tl c3398tr
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3398t⟩
theorem c3398tll_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tll.values = true := by
  decide +kernel
theorem c3398tlr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tlr.values = true := by
  decide +kernel
theorem c3398tl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3398tll c3398tlr (by decide +kernel) c3398tll_closed c3398tlr_closed
theorem c3398trl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398trl.values = true := by
  decide +kernel
theorem c3398trr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398trr.values = true := by
  decide +kernel
theorem c3398tr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3398trl c3398trr (by decide +kernel) c3398trl_closed c3398trr_closed
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3398tl c3398tr (by decide +kernel) c3398tl_closed c3398tr_closed
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 2177915537
noncomputable def c3399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43320fcf0fccff0ff000c0cf0c0f00c1
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3399t⟩
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  decide +kernel
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 4744315217
noncomputable def c3400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf400103070c1f3c0ff000c0c3033c3ff0
noncomputable def c3400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200cb0320cc8ffdc3f43fdcff7ffd
noncomputable def c3400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3400tll c3400tlr
noncomputable def c3400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf380f3c3cf0cefccb00e03383ce
noncomputable def c3400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccf3fcfff3303fccf
noncomputable def c3400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3400trl c3400trr
noncomputable def c3400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3400tl c3400tr
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3400t⟩
theorem c3400tll_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tll.values = true := by
  decide +kernel
theorem c3400tlr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tlr.values = true := by
  decide +kernel
theorem c3400tl_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3400tll c3400tlr (by decide +kernel) c3400tll_closed c3400tlr_closed
theorem c3400trl_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400trl.values = true := by
  decide +kernel
theorem c3400trr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400trr.values = true := by
  decide +kernel
theorem c3400tr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3400trl c3400trr (by decide +kernel) c3400trl_closed c3400trr_closed
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3400tl c3400tr (by decide +kernel) c3400tl_closed c3400tr_closed
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 4747515217
noncomputable def c3401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc80320cc8ffdc3f43fdcff7ffd
noncomputable def c3401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3401tll c3401tlr
noncomputable def c3401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3cecf380cefcc800ec03b0ce
noncomputable def c3401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c3401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3401trl c3401trr
noncomputable def c3401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3401tl c3401tr
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3401t⟩
theorem c3401tll_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tll.values = true := by
  decide +kernel
theorem c3401tlr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tlr.values = true := by
  decide +kernel
theorem c3401tl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3401tll c3401tlr (by decide +kernel) c3401tll_closed c3401tlr_closed
theorem c3401trl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401trl.values = true := by
  decide +kernel
theorem c3401trr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401trr.values = true := by
  decide +kernel
theorem c3401tr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3401trl c3401trr (by decide +kernel) c3401trl_closed c3401trr_closed
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3401tl c3401tr (by decide +kernel) c3401tl_closed c3401tr_closed
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 4750715217
noncomputable def c3402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c3402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xeccc8f32fcc8032cff4ffdfff4332
noncomputable def c3402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3402tll c3402tlr
noncomputable def c3402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc330fcf3ce033b0ce0f38033
noncomputable def c3402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffcc00f033fccf
noncomputable def c3402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3402trl c3402trr
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3402t⟩
theorem c3402tll_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tll.values = true := by
  decide +kernel
theorem c3402tlr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tlr.values = true := by
  decide +kernel
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3402tll c3402tlr (by decide +kernel) c3402tll_closed c3402tlr_closed
theorem c3402trl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402trl.values = true := by
  decide +kernel
theorem c3402trr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402trr.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3402trl c3402trr (by decide +kernel) c3402trl_closed c3402trr_closed
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 4757115217
noncomputable def c3403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0cec03b30ecf383fd03040fd33c003030c0f303fc0332
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  decide +kernel
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 4760315217
noncomputable def c3404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4c013c040c133c0ff000c0c303cc0001
noncomputable def c3404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3ce0fccccfc03b30e00c8332003b0ce
noncomputable def c3404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3404tl c3404tr
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3404t⟩
theorem c3404tl_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tl.values = true := by
  decide +kernel
theorem c3404tr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tr.values = true := by
  decide +kernel
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3404tl c3404tr (by decide +kernel) c3404tl_closed c3404tr_closed
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 4763515217
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30c80c133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3333c3cfc3383ce3ccb00e033b3ce
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 4766715217
noncomputable def c3406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c3406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338f32fccb00ec0c8332cff4ffdfff7332
noncomputable def c3406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3406tll c3406tlr
noncomputable def c3406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf3f0cc3330f3b3ce30cf333
noncomputable def c3406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff03cccfcfccff3ffcfccf
noncomputable def c3406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3406trl c3406trr
noncomputable def c3406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3406tl c3406tr
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3406t⟩
theorem c3406tll_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tll.values = true := by
  decide +kernel
theorem c3406tlr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tlr.values = true := by
  decide +kernel
theorem c3406tl_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3406tll c3406tlr (by decide +kernel) c3406tll_closed c3406tlr_closed
theorem c3406trl_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406trl.values = true := by
  decide +kernel
theorem c3406trr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406trr.values = true := by
  decide +kernel
theorem c3406tr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3406trl c3406trr (by decide +kernel) c3406trl_closed c3406trr_closed
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3406tl c3406tr (by decide +kernel) c3406tl_closed c3406tr_closed
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 4776315217
noncomputable def c3407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c1c304ff000c0cf0f3c3ff0
noncomputable def c3407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbffd0ff73fd3ff4332
noncomputable def c3407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3407tll c3407tlr
noncomputable def c3407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fec0f80fec3fb3fe
noncomputable def c3407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c3407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3407trl c3407trr
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3407t⟩
theorem c3407tll_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tll.values = true := by
  decide +kernel
theorem c3407tlr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tlr.values = true := by
  decide +kernel
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3407tll c3407tlr (by decide +kernel) c3407tll_closed c3407tlr_closed
theorem c3407trl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407trl.values = true := by
  decide +kernel
theorem c3407trr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407trr.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3407trl c3407trr (by decide +kernel) c3407trl_closed c3407trr_closed
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 4779515217
noncomputable def c3408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32cff4ffdfff7c32
noncomputable def c3408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3408tll c3408tlr
noncomputable def c3408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff83fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c3408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3408trl c3408trr
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3408t⟩
theorem c3408tll_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tll.values = true := by
  decide +kernel
theorem c3408tlr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tlr.values = true := by
  decide +kernel
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3408tll c3408tlr (by decide +kernel) c3408tll_closed c3408tlr_closed
theorem c3408trl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408trl.values = true := by
  decide +kernel
theorem c3408trr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408trr.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3408trl c3408trr (by decide +kernel) c3408trl_closed c3408trr_closed
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 4782715217
noncomputable def c3409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7032
noncomputable def c3409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3409tll c3409tlr
noncomputable def c3409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc330fcc3fec0f80fec3fb3fe
noncomputable def c3409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccfffccc0f333c3cf
noncomputable def c3409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3409trl c3409trr
noncomputable def c3409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3409tl c3409tr
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3409t⟩
theorem c3409tll_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tll.values = true := by
  decide +kernel
theorem c3409tlr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tlr.values = true := by
  decide +kernel
theorem c3409tl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3409tll c3409tlr (by decide +kernel) c3409tll_closed c3409tlr_closed
theorem c3409trl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409trl.values = true := by
  decide +kernel
theorem c3409trr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409trr.values = true := by
  decide +kernel
theorem c3409tr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3409trl c3409trr (by decide +kernel) c3409trl_closed c3409trr_closed
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3409tl c3409tr (by decide +kernel) c3409tl_closed c3409tr_closed
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 4789115217
noncomputable def c3410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0cc8ff000c0cf0030703e
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3410t⟩
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  decide +kernel
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 4792315217
noncomputable def c3411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0fe0cfb33ecff83323f043fd030403033c0ff0330703e
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3411t⟩
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  decide +kernel
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 4798715217
noncomputable def c3412tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3412tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7032
noncomputable def c3412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3412tll c3412tlr
noncomputable def c3412trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f333cfcf30fcc3fec0f80fec3fb3fe
noncomputable def c3412trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccfffcfc0f333c3cf
noncomputable def c3412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3412trl c3412trr
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3412t⟩
theorem c3412tll_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tll.values = true := by
  decide +kernel
theorem c3412tlr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tlr.values = true := by
  decide +kernel
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3412tll c3412tlr (by decide +kernel) c3412tll_closed c3412tlr_closed
theorem c3412trl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412trl.values = true := by
  decide +kernel
theorem c3412trr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412trr.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3412trl c3412trr (by decide +kernel) c3412trl_closed c3412trr_closed
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 8577915397
noncomputable def c3413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc330ff7f0c03043320c30c0cf030ff000c0cf00030f0c
noncomputable def c3413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fff3003fcf33ccff330fccc0f
noncomputable def c3413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3413tl c3413tr
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3413t⟩
theorem c3413tl_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413tl.values = true := by
  decide +kernel
theorem c3413tr_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413tr.values = true := by
  decide +kernel
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3413tl c3413tr (by decide +kernel) c3413tl_closed c3413tr_closed
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 14977915237
noncomputable def c3414tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccc0033c00cf033330f0000c300300c3c3f0f0
noncomputable def c3414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff403fdc0ff700c13cf33f3cc00307c0c1
noncomputable def c3414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c3414tll c3414tlr
noncomputable def c3414trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3fccc80ff3c3fcfc332fcff40332c0cc8f332
noncomputable def c3414trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffff3fffffcc33ffccffc3fff
noncomputable def c3414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c3414trl c3414trr
noncomputable def c3414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3414tl c3414tr
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3414t⟩
theorem c3414tll_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tll.values = true := by
  decide +kernel
theorem c3414tlr_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tlr.values = true := by
  decide +kernel
theorem c3414tl_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c3414tll c3414tlr (by decide +kernel) c3414tll_closed c3414tlr_closed
theorem c3414trl_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414trl.values = true := by
  decide +kernel
theorem c3414trr_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414trr.values = true := by
  decide +kernel
theorem c3414tr_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c3414trl c3414trr (by decide +kernel) c3414trl_closed c3414trr_closed
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3414tl c3414tr (by decide +kernel) c3414tl_closed c3414tr_closed
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 14977915337
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fdff300c10ccbf0cf030f0c003003033c0ff03033ccc
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 14977915537
noncomputable def c3416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c0cf00fc3c3c
noncomputable def c3416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fdfff00c10f04332
noncomputable def c3416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3416tl c3416tr
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416tl_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tl.values = true := by
  decide +kernel
theorem c3416tr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tr.values = true := by
  decide +kernel
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3416tl c3416tr (by decide +kernel) c3416tl_closed c3416tr_closed
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 16257915217
noncomputable def c3417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43320fcfc3df3f4ff000c0cf003043fd
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  decide +kernel
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 17544315217
noncomputable def c3418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc320ff4cfdf3f73fdc0f70010304cf000c3c303fc30fd
noncomputable def c3418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3ccfce333bcceff38ff3
noncomputable def c3418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3418tl c3418tr
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3418t⟩
theorem c3418tl_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tl.values = true := by
  decide +kernel
theorem c3418tr_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tr.values = true := by
  decide +kernel
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3418tl c3418tr (by decide +kernel) c3418tl_closed c3418tr_closed
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 17547515217
noncomputable def c3419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c3419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8032cff4ffdfff7032
noncomputable def c3419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3419tll c3419tlr
noncomputable def c3419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff383cecf38fcec338ccec03bc0e033bcce
noncomputable def c3419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffcfccff3ffcfcff
noncomputable def c3419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3419trl c3419trr
noncomputable def c3419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3419tl c3419tr
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3419t⟩
theorem c3419tll_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tll.values = true := by
  decide +kernel
theorem c3419tlr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tlr.values = true := by
  decide +kernel
theorem c3419tl_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3419tll c3419tlr (by decide +kernel) c3419tll_closed c3419tlr_closed
theorem c3419trl_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419trl.values = true := by
  decide +kernel
theorem c3419trr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419trr.values = true := by
  decide +kernel
theorem c3419tr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3419trl c3419trr (by decide +kernel) c3419trl_closed c3419trr_closed
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3419tl c3419tr (by decide +kernel) c3419tl_closed c3419tr_closed
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 17550715217
noncomputable def c3420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0eccc8f32fcc8c32cff4ffdfff4332
noncomputable def c3420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3420tll c3420tlr
noncomputable def c3420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc330fcffce333bcce3f3b033
noncomputable def c3420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcf03fc3ffcff
noncomputable def c3420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3420trl c3420trr
noncomputable def c3420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3420tl c3420tr
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3420t⟩
theorem c3420tll_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tll.values = true := by
  decide +kernel
theorem c3420tlr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tlr.values = true := by
  decide +kernel
theorem c3420tl_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3420tll c3420tlr (by decide +kernel) c3420tll_closed c3420tlr_closed
theorem c3420trl_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420trl.values = true := by
  decide +kernel
theorem c3420trr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420trr.values = true := by
  decide +kernel
theorem c3420tr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3420trl c3420trr (by decide +kernel) c3420trl_closed c3420trr_closed
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3420tl c3420tr (by decide +kernel) c3420tl_closed c3420tr_closed
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 17560315217
noncomputable def c3421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00c3c3f0f00f3c3f330000c3f030ff0c3ff30
noncomputable def c3421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd3c3f4fcfd00ff4333dfffc000c1030f43f3d
noncomputable def c3421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c3421tll c3421tlr
noncomputable def c3421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcce0cc383f0e3c338f3323c0c8fc3200cc8ff32
noncomputable def c3421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0cff0cffc303f3ff3800f303fcc3c3f
noncomputable def c3421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3421trl c3421trr
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3421t⟩
theorem c3421tll_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tll.values = true := by
  decide +kernel
theorem c3421tlr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tlr.values = true := by
  decide +kernel
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c3421tll c3421tlr (by decide +kernel) c3421tll_closed c3421tlr_closed
theorem c3421trl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trl.values = true := by
  decide +kernel
theorem c3421trr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trr.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3421trl c3421trr (by decide +kernel) c3421trl_closed c3421trr_closed
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 17563515217
noncomputable def c3422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fd0ff403233c0ff000c0c303cc00c1
noncomputable def c3422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff383f333fff0e303bc0e3c3bcce
noncomputable def c3422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3422tl c3422tr
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3422t⟩
theorem c3422tl_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tl.values = true := by
  decide +kernel
theorem c3422tr_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tr.values = true := by
  decide +kernel
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3422tl c3422tr (by decide +kernel) c3422tl_closed c3422tr_closed
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 17576315217
noncomputable def c3423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f7cfd0ff7c0100c0cf03fc00c1
noncomputable def c3423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe30fbc3ef3f83f3
noncomputable def c3423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3423tl c3423tr
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3423t⟩
theorem c3423tl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tl.values = true := by
  decide +kernel
theorem c3423tr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tr.values = true := by
  decide +kernel
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3423tl c3423tr (by decide +kernel) c3423tl_closed c3423tr_closed
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 17579515217
noncomputable def c3424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffffe33fbcfe3ff83f3
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3424t⟩
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tl.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tr.values = true := by
  decide +kernel
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 17582715217
noncomputable def c3425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332f0fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3425t⟩
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tl.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 17592315217
noncomputable def c3426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83fd3ff40c100c0cf03fc0cfd
noncomputable def c3426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c3426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3426tl c3426tr
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426tl_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tl.values = true := by
  decide +kernel
theorem c3426tr_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tr.values = true := by
  decide +kernel
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3426tl c3426tr (by decide +kernel) c3426tl_closed c3426tr_closed
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 17598715217
noncomputable def c3427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0fcc3fd0cc8ff000c0cf00307c3e
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3427t⟩
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  decide +kernel
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 21377915397
noncomputable def c3428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0cc8fcc03043c13fc0ccc00c00f033c03cc
noncomputable def c3428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fc33f33cc3f33fcff3f
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3428t⟩
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tl.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tr.values = true := by
  decide +kernel
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 21377915437
noncomputable def c3429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c3429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff0ff43320f04cfdf3f43f3
noncomputable def c3429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3429tl c3429tr
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3429t⟩
theorem c3429tl_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tl.values = true := by
  decide +kernel
theorem c3429tr_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tr.values = true := by
  decide +kernel
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3429tl c3429tr (by decide +kernel) c3429tl_closed c3429tr_closed
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 23947515217
noncomputable def c3430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff033833200383ce0ff40c103f4cf000c0c303fc0032
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3430t⟩
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430t.values = true := by
  decide +kernel
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 23979515217
noncomputable def c3431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e3c3f803fdfc0c8033200304f0fd000c3f0300c3c3f0fd
noncomputable def c3431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffffffe03fcc33ff03ff83ffe0cff8f3fefcff8fffe
noncomputable def c3431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3431tl c3431tr
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3431t⟩
theorem c3431tl_closed : every (GhostNGram.checkLocal c3431M c3431S 2) c3431tl.values = true := by
  decide +kernel
theorem c3431tr_closed : every (GhostNGram.checkLocal c3431M c3431S 2) c3431tr.values = true := by
  decide +kernel
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 2) c3431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3431tl c3431tr (by decide +kernel) c3431tl_closed c3431tr_closed
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 1153915237
noncomputable def c3432tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32013bf001ce971efc0073a5c7e28000d531ef78e77c443e28000d53007c0073a5c01de39df1100038e77c24c51e000e6c3145000050c000000006028a50000180000e000e640ef78e77c44
noncomputable def c3432tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1efc0e778d301f039de34cefc0e778d37bdf3bc5f88077cef17e23bdf3bc5f880000e774837e2801b1ea80004ee93823e2801b1ea9f8a0073bbdc514000d8a4f8a0073bbd00000190e08003cef17e2
noncomputable def c3432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 474013) c3432tl c3432tr
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cee01cc0018000), (unpackWindows 11 3 5 0xf7e0efc00f87e287c51ef79def01df8a280038000), c3432t⟩
theorem c3432tl_closed : every (GhostNGram.checkLocal c3432M c3432S 2) c3432tl.values = true := by
  decide +kernel
theorem c3432tr_closed : every (GhostNGram.checkLocal c3432M c3432S 2) c3432tr.values = true := by
  decide +kernel
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 2) c3432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 474013) c3432tl c3432tr (by decide +kernel) c3432tl_closed c3432tr_closed
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 1157115257
noncomputable def c3433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4fcc030403d0330ccc00c0cf03fc03cc
noncomputable def c3433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f30cc83f2c3f43fdcff43ce
noncomputable def c3433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3433tl c3433tr
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433tl_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tl.values = true := by
  decide +kernel
theorem c3433tr_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tr.values = true := by
  decide +kernel
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3433tl c3433tr (by decide +kernel) c3433tl_closed c3433tr_closed
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 1160315257
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c0f4ccc00c0cf03fc0fcc
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83ce
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 1163515257
noncomputable def c3435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c0f40fd3fc0ccc00c0c3033c0fcc
noncomputable def c3435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce33cc3f30fc800ecff40320cc80ce
noncomputable def c3435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3435tl c3435tr
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3435t⟩
theorem c3435tl_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tl.values = true := by
  decide +kernel
theorem c3435tr_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tr.values = true := by
  decide +kernel
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3435tl c3435tr (by decide +kernel) c3435tl_closed c3435tr_closed
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 1173115257
noncomputable def c3436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d3f300c1c0f4ff000c033033c0ccc
noncomputable def c3436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83ce
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3436t⟩
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tl.values = true := by
  decide +kernel
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tr.values = true := by
  decide +kernel
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 1176315257
noncomputable def c3437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dccf4fcc0c040c133c0ff000c0c303cc0ccc
noncomputable def c3437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce33cc3f300c8332c3f43fdcff43f2
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3437t⟩
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tl.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tr.values = true := by
  decide +kernel
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 1179515257
noncomputable def c3438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320f3b0fd030703d333003033c0ff03f303fd
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3438t⟩
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  decide +kernel
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 1189115257
noncomputable def c3439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320ffb0fd030703d333003033c0ff03f303fd
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3439t⟩
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  decide +kernel
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 1205115257
noncomputable def c3440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300c10f04ff000c0cf00fc0ccc
noncomputable def c3440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83fe
noncomputable def c3440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3440tl c3440tr
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440tl_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tl.values = true := by
  decide +kernel
theorem c3440tr_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tr.values = true := by
  decide +kernel
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3440tl c3440tr (by decide +kernel) c3440tl_closed c3440tr_closed
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 1208315257
noncomputable def c3441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40c10f04ccc00c0cf03fc0fcc
noncomputable def c3441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83fe
noncomputable def c3441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3441tl c3441tr
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3441t⟩
theorem c3441tl_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tl.values = true := by
  decide +kernel
theorem c3441tr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tr.values = true := by
  decide +kernel
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3441tl c3441tr (by decide +kernel) c3441tl_closed c3441tr_closed
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 1211515257
noncomputable def c3442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320ffb0fd030703d333003033c0ff03f303fd
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  decide +kernel
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 1214715257
noncomputable def c3443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320ffb0fd030703d333003033c0ff03f303fd
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3443t⟩
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  decide +kernel
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 1157115277
noncomputable def c3444tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc003000ccc033330f0000c030300c3c0000c
noncomputable def c3444tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f33f3cc03f3333cc30f33c3cc0cf30f3cc
noncomputable def c3444tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c3444tlll c3444tllr
noncomputable def c3444tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd0030700c1003f4ffccf3f303fcccff33ffcc
noncomputable def c3444tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ccb033230cc80032c0ff4c3fdf0ff40332
noncomputable def c3444tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3444tlrl c3444tlrr
noncomputable def c3444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c3444tll c3444tlr
noncomputable def c3444trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce3ffcbfff2000383ff2c3fc8cff2f3fcb3ff2
noncomputable def c3444trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f3bc3ce03f3b03ce3033bc0ce00f38c3ce
noncomputable def c3444trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c3444trll c3444trlr
noncomputable def c3444trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fccffcef3f383fcecff3bffce
noncomputable def c3444trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c3444trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c3444trrl c3444trrr
noncomputable def c3444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c3444trl c3444trr
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3444t⟩
theorem c3444tlll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlll.values = true := by
  decide +kernel
theorem c3444tllr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tllr.values = true := by
  decide +kernel
theorem c3444tll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c3444tlll c3444tllr (by decide +kernel) c3444tlll_closed c3444tllr_closed
theorem c3444tlrl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlrl.values = true := by
  decide +kernel
theorem c3444tlrr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlrr.values = true := by
  decide +kernel
theorem c3444tlr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3444tlrl c3444tlrr (by decide +kernel) c3444tlrl_closed c3444tlrr_closed
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c3444tll c3444tlr (by decide +kernel) c3444tll_closed c3444tlr_closed
theorem c3444trll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trll.values = true := by
  decide +kernel
theorem c3444trlr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trlr.values = true := by
  decide +kernel
theorem c3444trl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c3444trll c3444trlr (by decide +kernel) c3444trll_closed c3444trlr_closed
theorem c3444trrl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trrl.values = true := by
  decide +kernel
theorem c3444trrr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trrr.values = true := by
  decide +kernel
theorem c3444trr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c3444trrl c3444trrr (by decide +kernel) c3444trrl_closed c3444trrr_closed
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c3444trl c3444trr (by decide +kernel) c3444trl_closed c3444trr_closed
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 1160315277
noncomputable def c3445tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x307003dfff303fcc3ff3300013cf33f0cc0cf3030f0000c330303c333f3cc
noncomputable def c3445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc833f2300c8cffdf3ff7c03203ff4c3fdf0ff403fd303f7c0fdc0ff70ffd
noncomputable def c3445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c3445tll c3445tlr
noncomputable def c3445trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f383fce03f38c3cef0f38cfce3033bfff2f00383ff2fcfc80ff23ffcbc0ce
noncomputable def c3445trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff3f3fcc0ff333fcc3ff33cfcfc3f30cfcfc0f3fff38c0f330fcff3f3
noncomputable def c3445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c3445trl c3445trr
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3445t⟩
theorem c3445tll_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tll.values = true := by
  decide +kernel
theorem c3445tlr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tlr.values = true := by
  decide +kernel
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c3445tll c3445tlr (by decide +kernel) c3445tll_closed c3445tlr_closed
theorem c3445trl_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445trl.values = true := by
  decide +kernel
theorem c3445trr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445trr.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c3445trl c3445trr (by decide +kernel) c3445trl_closed c3445trr_closed
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 1163515277
noncomputable def c3446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd0030700c13ff303fcccff33ffcc3cf3033ccccf3030f0000c03030cc3c3f3cc
noncomputable def c3446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff2f3fc83ff2c3fcbc33203fc8cff2c0cc8003200cc8c3fd00ff703fdf0ff4c332
noncomputable def c3446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c3446tll c3446tlr
noncomputable def c3446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcec3f38cfcef0f3b03ce30f380fcef033b00ce3033b000efffc8000e0033803ce
noncomputable def c3446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3f0fcf03f330fcfffcecff38ffce00fcc0ff3
noncomputable def c3446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c3446trl c3446trr
noncomputable def c3446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c3446tl c3446tr
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3446t⟩
theorem c3446tll_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tll.values = true := by
  decide +kernel
theorem c3446tlr_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tlr.values = true := by
  decide +kernel
theorem c3446tl_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c3446tll c3446tlr (by decide +kernel) c3446tll_closed c3446tlr_closed
theorem c3446trl_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446trl.values = true := by
  decide +kernel
theorem c3446trr_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446trr.values = true := by
  decide +kernel
theorem c3446tr_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c3446trl c3446trr (by decide +kernel) c3446trl_closed c3446trr_closed
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c3446tl c3446tr (by decide +kernel) c3446tl_closed c3446tr_closed
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 1173115277
noncomputable def c3447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30cf000c0c303cc0ff0
noncomputable def c3447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0cecf3b00e0ff43320fcb30e
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3447t⟩
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tl.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tr.values = true := by
  decide +kernel
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 1176315277
noncomputable def c3448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304fcc0004c0133c0ff000c0c303cc0ccc
noncomputable def c3448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30ec33b3ce0fc800e0ff40320ccb00e
noncomputable def c3448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3448tl c3448tr
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3448t⟩
theorem c3448tl_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tl.values = true := by
  decide +kernel
theorem c3448tr_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tr.values = true := by
  decide +kernel
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3448tl c3448tr (by decide +kernel) c3448tl_closed c3448tr_closed
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 1182715277
noncomputable def c3449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330cccc33300cccfc33ff0cf0303cf00c3c330f0cccc00030cc0c33c30cfcc33cf0
noncomputable def c3449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc8cc3200cc8cffd00ff4c3fd300c8c0fdcff3000c1ccf3330cccf33033cc0ff30ccfd
noncomputable def c3449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c3449tll c3449tlr
noncomputable def c3449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f38ccce30f38c0ce33c3800ce03338cc0e33fc8c00e30fc8c0f2033c8ccf203fc8c30e
noncomputable def c3449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcc3f33cfccf33f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c3449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c3449trl c3449trr
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c3449t⟩
theorem c3449tll_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tll.values = true := by
  decide +kernel
theorem c3449tlr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tlr.values = true := by
  decide +kernel
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c3449tll c3449tlr (by decide +kernel) c3449tll_closed c3449tlr_closed
theorem c3449trl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trl.values = true := by
  decide +kernel
theorem c3449trr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trr.values = true := by
  decide +kernel
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c3449trl c3449trr (by decide +kernel) c3449trl_closed c3449trr_closed
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 1189115277
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1303f733cc0ff333fcccc03330cc000c330300c3c033cc
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f303fcc0ffe33ff833f3300f8c0fe300c8033203fc8c3fe
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 1205115277
noncomputable def c3451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf03e0cc83f2c3f8fcc0304ff000c0cf033303fd
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3451t⟩
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  decide +kernel
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 1208315277
noncomputable def c3452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f040c13304ccc00c0cf03fc0fcc
noncomputable def c3452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecff833e0cc83f2c0fb33e
noncomputable def c3452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3452tl c3452tr
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3452t⟩
theorem c3452tl_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tl.values = true := by
  decide +kernel
theorem c3452tr_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tr.values = true := by
  decide +kernel
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3452tl c3452tr (by decide +kernel) c3452tl_closed c3452tr_closed
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 1211515277
noncomputable def c3453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3033cc3cf33f3ccfc030f0cc000c330300c3c3f0cc
noncomputable def c3453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f200cc8f0f2fc3c803fdfff3000c1f03f7c032
noncomputable def c3453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c3453tll c3453tlr
noncomputable def c3453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fef00f8c0fef03f8fff2fcfc80ff20ffcbfff2
noncomputable def c3453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3ffff8f3f3fcfcc3ffe03ff8cffef3ff8fffe
noncomputable def c3453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c3453trl c3453trr
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3453t⟩
theorem c3453tll_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tll.values = true := by
  decide +kernel
theorem c3453tlr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tlr.values = true := by
  decide +kernel
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c3453tll c3453tlr (by decide +kernel) c3453tll_closed c3453tlr_closed
theorem c3453trl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trl.values = true := by
  decide +kernel
theorem c3453trr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trr.values = true := by
  decide +kernel
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c3453trl c3453trr (by decide +kernel) c3453trl_closed c3453trr_closed
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 1214715277
noncomputable def c3454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecff833203043fd333003033c0ff03f303f2
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  decide +kernel
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3455M : Machine 4 := unpackMachine4 2433915297
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f690071abdb494000f0c4f690071abd0000000c804ef78e35b6c7bde38d6db00000071a9db49e000e380f6900035447da4000d5100038003890000000006024a60000180000e38d6c900778e35b6c
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1efb007195701ec01c655cefb00719573bec38d772ed25000060f01ec38d772defb0e35dcb7bdf1aedf68077c6bb7da3bdf1aedf69f6900787aa00011aa4e08f6900787aa000f1aedf680000e35483
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 11 3 5 0xf7d8efb00f67da47b49ef79def01df69280038000), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 2) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 2) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 2) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 8833915297
noncomputable def c3456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30cf000c0c303cc0ff0
noncomputable def c3456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f30ff43320fcb00f
noncomputable def c3456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3456tl c3456tr
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456tl_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tl.values = true := by
  decide +kernel
theorem c3456tr_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tr.values = true := by
  decide +kernel
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3456tl c3456tr (by decide +kernel) c3456tl_closed c3456tr_closed
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 11393915297
noncomputable def c3457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c3457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83f3
noncomputable def c3457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3457tl c3457tr
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457tl_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tl.values = true := by
  decide +kernel
theorem c3457tr_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tr.values = true := by
  decide +kernel
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3457tl c3457tr (by decide +kernel) c3457tl_closed c3457tr_closed
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 16513915297
noncomputable def c3458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff30ffc0ff2cfff4033203fcc03fdcc0f730fd0ff3000300c3c033cc0030733fd
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3458t⟩
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458t.values = true := by
  decide +kernel
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 21633915297
noncomputable def c3459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30cc83f2c0fcfcc0304ff000c0cf033303fd
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3459t⟩
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  decide +kernel
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 2433915437
noncomputable def c3460tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbcdc000e6d0f7980035c4000e38d6e91ce700039b49b9c000e6d1ce9800058c9ba60001631d358000180000000006026b58000180bcd600016300038003890
noncomputable def c3460tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b9c01b5d3ef37006d74f000038d520cf79806d72f739c01b5d3e6e980036ad00000190e0af3580036ad0000000c8040000071a9d73a6000dab400046a9382
noncomputable def c3460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33152244180) c3460tl c3460tr
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 10 3 5 0x7b9ef39ba6e74ef374dce739d79ac0038000), c3460t⟩
theorem c3460tl_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tl.values = true := by
  decide +kernel
theorem c3460tr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tr.values = true := by
  decide +kernel
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33152244180) c3460tl c3460tr (by decide +kernel) c3460tl_closed c3460tr_closed
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 6273915437
noncomputable def c3461tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x356f80037f5ed56000deb616f80037f50000000c804fda80035cc01fa01ceb900000073c9dd5be0003a90003800399085be0003a92dfe800018000000000602ab58000180ed5600016300038e79ea4
noncomputable def c3461tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac2c01bf5fedab006fd7f85b4000ecfcfda806f82fed60000ecff56d0003b3fac2c000183f5660000483000039e520edab0009fb200013ca4e0ab0b0009fb28598000120edab000060f
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf201cc0018000), (unpackWindows 12 3 5 0xd5bf0b7c07eeada85b56d5ab0b1fb5ed61daac0038000), c3461t⟩
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 2) c3461tl.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 2) c3461tr.values = true := by
  decide +kernel
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 2) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 8833915437
noncomputable def c3462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f30cc83f20f3c3fd3ff4cfdfff00c1f3f7ffd
noncomputable def c3462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3462tl c3462tr
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3462t⟩
theorem c3462tl_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tl.values = true := by
  decide +kernel
theorem c3462tr_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tr.values = true := by
  decide +kernel
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3462tl c3462tr (by decide +kernel) c3462tl_closed c3462tr_closed
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 10113915437
noncomputable def c3463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c3463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf43010304ffcfcf0cfcf3f3ffc
noncomputable def c3463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3463tll c3463tlr
noncomputable def c3463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffd00cbcfdfcf40fd33f43fd
noncomputable def c3463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c3463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3463trl c3463trr
noncomputable def c3463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3463tl c3463tr
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3463t⟩
theorem c3463tll_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tll.values = true := by
  decide +kernel
theorem c3463tlr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tlr.values = true := by
  decide +kernel
theorem c3463tl_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3463tll c3463tlr (by decide +kernel) c3463tll_closed c3463tlr_closed
theorem c3463trl_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463trl.values = true := by
  decide +kernel
theorem c3463trr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463trr.values = true := by
  decide +kernel
theorem c3463tr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3463trl c3463trr (by decide +kernel) c3463trl_closed c3463trr_closed
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3463tl c3463tr (by decide +kernel) c3463tl_closed c3463tr_closed
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 12673915437
noncomputable def c3464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c3464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4ffcfcf0cfcf3f3ffc
noncomputable def c3464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3464tll c3464tlr
noncomputable def c3464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0330ccc0f23ff7ffd0cc83f2
noncomputable def c3464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c3464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3464trl c3464trr
noncomputable def c3464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3464tl c3464tr
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3464t⟩
theorem c3464tll_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tll.values = true := by
  decide +kernel
theorem c3464tlr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tlr.values = true := by
  decide +kernel
theorem c3464tl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3464tll c3464tlr (by decide +kernel) c3464tll_closed c3464tlr_closed
theorem c3464trl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464trl.values = true := by
  decide +kernel
theorem c3464trr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464trr.values = true := by
  decide +kernel
theorem c3464tr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3464trl c3464trr (by decide +kernel) c3464trl_closed c3464trr_closed
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3464tl c3464tr (by decide +kernel) c3464tl_closed c3464tr_closed
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 15233915437
noncomputable def c3465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0ff000c3c3033c3c3c
noncomputable def c3465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffc33233f7cfd0ff43f2
noncomputable def c3465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3465tl c3465tr
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3465t⟩
theorem c3465tl_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tl.values = true := by
  decide +kernel
theorem c3465tr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tr.values = true := by
  decide +kernel
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3465tl c3465tr (by decide +kernel) c3465tl_closed c3465tr_closed
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 16513915437
noncomputable def c3466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffffff4332f3f43fd3ff43f2
noncomputable def c3466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3466tl c3466tr
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3466t⟩
theorem c3466tl_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tl.values = true := by
  decide +kernel
theorem c3466tr_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tr.values = true := by
  decide +kernel
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3466tl c3466tr (by decide +kernel) c3466tl_closed c3466tr_closed
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 21633915437
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff43320f04cfdf3f43f2
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 22913915437
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f07cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffffff4332f3f43fd3ff43f2
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 25473915437
noncomputable def c3469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0ff000c3c3033c3c3c
noncomputable def c3469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffc33233f7cfd0ff43f2
noncomputable def c3469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3469tl c3469tr
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3469t⟩
theorem c3469tl_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tl.values = true := by
  decide +kernel
theorem c3469tr_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tr.values = true := by
  decide +kernel
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3469tl c3469tr (by decide +kernel) c3469tl_closed c3469tr_closed
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 10113915457
noncomputable def c3470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0307c3d0cf4cfc00c0cf03fc0ffc
noncomputable def c3470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c3f20ff7ffd0cc80f3
noncomputable def c3470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3470tl c3470tr
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470tl_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tl.values = true := by
  decide +kernel
theorem c3470tr_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tr.values = true := by
  decide +kernel
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3470tl c3470tr (by decide +kernel) c3470tl_closed c3470tr_closed
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 16513915457
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 21633915457
noncomputable def c3472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c3472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3fffff4332f3f43fd3ff43f2
noncomputable def c3472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3472tl c3472tr
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3472t⟩
theorem c3472tl_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tl.values = true := by
  decide +kernel
theorem c3472tr_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tr.values = true := by
  decide +kernel
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3472tl c3472tr (by decide +kernel) c3472tl_closed c3472tr_closed
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 22913915457
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 25473915457
noncomputable def c3474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f2fff43320fcfcfd0307c3d33f003033c0ff03ff03fd
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  decide +kernel
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 1160315477
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff7cffdf0ff403fd30ff40ffd303f400c1f00f433fc000c030f00fff3c0fd
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff33ffccf3f33c3cc33f303fcc0fce0ff3833ce03fc8f0ce3cf38ffce
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 1163515477
noncomputable def c3476tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff333fc3cff330f0000c030300c3c033fc
noncomputable def c3476tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff400fdc03f400c1cfff0fffcffff300c1
noncomputable def c3476tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c3476tlll c3476tllr
noncomputable def c3476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcb3ff23ffcbcff2c3fc8cff20ffcbc332c0cc8c332c00c8c3fdf0ff4003200cc80ff2
noncomputable def c3476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c3476tll c3476tlr
noncomputable def c3476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f380fcec3f38f3ce30f3bc3cefcf3803ce3c33bf0cec033b000ef003800cef033b03ce
noncomputable def c3476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc3f3c0fccc3f3fff383fcecff38ffce00fcc0ff3
noncomputable def c3476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c3476trl c3476trr
noncomputable def c3476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3476tl c3476tr
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3476t⟩
theorem c3476tlll_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tlll.values = true := by
  decide +kernel
theorem c3476tllr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tllr.values = true := by
  decide +kernel
theorem c3476tll_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c3476tlll c3476tllr (by decide +kernel) c3476tlll_closed c3476tllr_closed
theorem c3476tlr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tlr.values = true := by
  decide +kernel
theorem c3476tl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c3476tll c3476tlr (by decide +kernel) c3476tll_closed c3476tlr_closed
theorem c3476trl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trl.values = true := by
  decide +kernel
theorem c3476trr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trr.values = true := by
  decide +kernel
theorem c3476tr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c3476trl c3476trr (by decide +kernel) c3476trl_closed c3476trr_closed
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3476tl c3476tr (by decide +kernel) c3476tl_closed c3476tr_closed
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 1179515477
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff0ef33bfce303bc0e0cc83f20038f0e
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 1205115477
noncomputable def c3478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfc3e0cc83f2f3f8ffc0304ff000c0cf033f03fd
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  decide +kernel
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 1211515477
noncomputable def c3479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff833203043fd33f003033c0ff03ff03f2
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3479t⟩
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  decide +kernel
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 10113915497
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f033fccf0fc83f30ff40320ccbc0f
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 15233915497
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c6e773558003db5abde000e7b335780039ec0000000c8040038e37ca43e6a000d711f36800018000000000602ab68000180000e000e241ef780039ec
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcd5e01edf3c07c8071adf3e6a01edebdef7807b7cfabde01edf3f355800068f7be60001a3c00046e9382abe6000f6d40000064382000038dd20eaf9800068f
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128558964149) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6e01c40018000), (unpackWindows 10 3 5 0x7c9f35abe6f7cf357d5ef7bdf9aac0038000), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 2) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 2) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 2) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128558964149) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 16513915497
noncomputable def c3482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf0ff3cffc0ff2ffff4033203fcc03fdfc0f7f0fd0fff000300c3c033fc00307f3fd
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3482t⟩
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 2) c3482t.values = true := by
  decide +kernel
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 21633915497
noncomputable def c3483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f30cc83f2f0fcffc0304ff000c0cf033f03fd
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  decide +kernel
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 22913915497
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c10f04cfc00c0cf03fc0ffc
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc3f33ff43320fcbc3f
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 25473915497
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
