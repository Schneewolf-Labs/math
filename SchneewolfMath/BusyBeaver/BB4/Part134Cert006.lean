import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c585M : Machine 4 := unpackMachine4 2196643237
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1317cd93c2900123c4d94400032c32010268c9e276000000032014c5e000f0a4004cf16a448bd589b27600004d96180000000006022f5000018000123c5a91009a00789d8
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12019226c004d86489b4c5f365943c09880037930262cb0de4c098b278b3e0000321920c000626cb2600000190c080005864302026201e2cf9317800050f
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290876497) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x64f001e26cb4f131e27364f136586400c8cb0c0018000), (unpackWindows 4 3 5 0x26298bc0048000), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290876497) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 2196643257
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7ad3f71027001fada409c79feb694d623f3fca400000032014d62000fca5358bfcff29ac5401f9f600048fdac540012ff6b15000e0fd69b000000000602b1500001800038ff5a6c2b1579fe7d8
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9afad38fb4d623f5953d358bfd654f001369faa6c09a800389300120192a6c0007acce2700013f1920c004bfd66620000321920c09af9fed46000169f8c0809a807ed4600123f59989358800050f
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169fbcff007e7fac3f5bd69bfcf1f9e01900018000), (unpackWindows 4 3 5 0x26a9ac40048000), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 2196643277
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0bc3023c307f0c100c08fc0cff0300c0c000c3c0300f03000c1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cff00f3cccff3333c3ccfc33ff0cc0c333cc3bf30e0f0cc3333
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 2196643297
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc0c003043c0ccf030fc0cc3030cc0c000c3c03003033cc0c
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc38330eccc38f30ec0c08c3023c307f0c100c0bc302
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccffc3300ccf03330f0cf3c33c30cccc33f30ccfc33
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0f3fc3ccf00ffcccc30f30cccf33333cccf30f3
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 2196643337
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13178003b294c5f4936ca62f55a926c80000000c8040004a4320100016a4a4900048ed4944000000006022f5000018000014948600004b6d4944
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13219226c09880037930263290de4c004806489b0000321920d317800050f00012190c080988076a3e026326da8f9317d25250f
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x936c01d9b6a0ed4b525494a926c86400c9290c0018000), (unpackWindows 4 3 5 0x26298bc0048000), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 2196643377
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03000cc030c0cccc30f000c30300cc33f0
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bfc10008c023307cc1c3333cc0304fc1
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf0efc38033303bc0e3c0bf02003830e
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccfffcc00f3ccff33f3ccc0f
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 2196643397
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0333f0003333000c30300cc30f0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f04cc1f3073ccf03330cc3300c1
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cff0e0c0830e3c38033
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cc0ff3cfff3003fc0f
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 2196643457
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2f3d528c409b807aa614c5f4a4f4a400051832014c5e000f4a400b8f54a3100133d62f122f56a949b000123d62f10000528c180000000006022f500001800001aa32e900000003201
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12019226c004b06489b0262000de4d317800050f4c5f4a3143c098d18379300133d519780006a9465e00123d51978098807ac3e00000190c080003064302026349eb0f80000c86483
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41828199009) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa4f401ea7aa0f54d5294a4e946306400c9460c0018000), (unpackWindows 4 3 5 0x26298bc0048000), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41828199009) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 2196643477
noncomputable def c593tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30f30c0cc0c330f0cc30c30f30c3c030000c30030030c00330
noncomputable def c593tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3cc3cc3fc3cff0f00f3ccf0c0fc3c0f0f3cc300f0c33c3c3f0
noncomputable def c593tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53040) c593tlll c593tllr
noncomputable def c593tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c307f0c1f3ff000c1f0307c0fcf33f3c33c3f0f3fc3cf3cf3c3fc
noncomputable def c593tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc1cc00bf3c1f3f04ffc1ff307c3c1f33043cc13f304f3c1
noncomputable def c593tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c593tlrl c593tlrr
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c593tll c593tlr
noncomputable def c593trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf30b33c23fc0bff02cc30bf3020fc0b330200c0833023cc0b3f02
noncomputable def c593trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc3b30ce0fc3b3f0e3fc3b330e3cc38030ecc03b3c0e0cc3bf30e
noncomputable def c593trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c593trll c593trlr
noncomputable def c593trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03c0c0f3cfccfff3f003c3f333c3cc0c33ccf3b3fce0ccccfcf3
noncomputable def c593trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cffff3fff0ffc33ffccff0c3ff30f0f03cfc0fff03fcf0f
noncomputable def c593trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c593trrl c593trrr
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x3f3c3f00), c593t⟩
theorem c593tlll_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tlll.values = true := by
  decide +kernel
theorem c593tllr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tllr.values = true := by
  decide +kernel
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53040) c593tlll c593tllr (by decide +kernel) c593tlll_closed c593tllr_closed
theorem c593tlrl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tlrl.values = true := by
  decide +kernel
theorem c593tlrr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tlrr.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c593tlrl c593tlrr (by decide +kernel) c593tlrl_closed c593tlrr_closed
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trll_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trll.values = true := by
  decide +kernel
theorem c593trlr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trlr.values = true := by
  decide +kernel
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c593trll c593trlr (by decide +kernel) c593trll_closed c593trlr_closed
theorem c593trrl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trrl.values = true := by
  decide +kernel
theorem c593trrr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trrr.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c593trrl c593trrr (by decide +kernel) c593trrl_closed c593trrr_closed
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 2196643497
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0800c13c307f0c10f0f0fc3c000c3c030030f3fc3c
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ffccccf0f3fc3cc33333cc3bf30e030ccf333
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 2196643577
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf303ccfc003c30f00f0c3c033000c3030ccc03f0
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc080c20f04fc1ff040c133070fc3cf3f3ccff3cc1
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33333bcce00ccf0efc3bfc2f308fc20c380ce
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf0c3cf0ffc3cff3ffcccf33ccff33f3cfc0f
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 2196643597
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf303c30f3c3cc3c33f000c3030ccc003c
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e3f07fc10c08cc1c3f33fc0307cc1
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccc0f333cfc33fc3803330ccf33
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033cccff33cf0fffccc0ff03ff0f
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 2199851217
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ef535ad6f0bbd401b5bc2ef50dad6f09bf156f2ba26fc0dbcae89bf0d6f2ba2ef500036f00271cac2ba2ef537956c002710ac2ba2ef556156c0000000006026f50000180bbd43e55b0009c007cae8
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x123e6b135337b79ac5d7ddfcab78a5f77d5ade297ddf0ab78a4004d61ac4d7dde36b78a53378003e297dde01b78a40000003201bbd50ab5bc2ef572ad6f000015868805f77b5ade29
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3226952455920) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a21920d337800050f9bef56f34fa6fb8dbcd3e9beed6f34f80000c864830267cac34f800042b0d260001cac3498000006430200123e56185337b79586100010d10c08099807cd3e
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cdf0ac2fad337f2b0beb7dded6f155df77807c5577dde36f155df77d5bc5577ddf0ac155e6fb8f957c39beede55f0c004c34499b02675869e4c004806499b9bef5855f0df77f2b0557
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41204856723) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298225249) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xab78d6f06de007cac34de547cad615e5610ac3956c2adab5ad6b46d6806d868801900018000), (unpackWindows 6 3 5 0x26fb81337dde99bc0048000), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3226952455920) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41204856723) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298225249) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 2199859217
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7ad3f71027001fada409c79beb6900123f6b1553578fcdf294d5edf37ca4004b7dac550000000c806af5007e6d8abd5e6f9b6000e0fd69c000000000602af500001800038df5a7013578003f29
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9afad37fb4d5e3f5953d357b7d654f001369faa6c09a800379300120192a6c0007ad0e2700013f1920c004b7d68620000321920c09af9bed3e000169f8c0809a807ed3e00123f5a189357800050f
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169fbcdf007e6fac3f5bd69b7cd1f9a01900018000), (unpackWindows 4 3 5 0x26a9abc0048000), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 2199867217
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0bc3023f037fc0d00c0bf0c10303400c1000c3c0303c3043c0d
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cff00f3cccff3333c3ccfc33ff0cc0c333cc3bf30e0f0cc3333
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 2199875217
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc0d0f0340c0dc3034cc0dc0304f0c1000c3c03000307f0c1
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc38330eccc38f30ec0c08c3023f037fc0d00c0bc302
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccffc3300ccf03330f0cf3c33c30cccc33f30ccfc33
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0f3fc3ccf00ffcccc30f30cccf33333cccf30f3
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 2199899217
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8b5f4a528f5af7d294a3d02634a528d53168003c297cda000f0a5316d294a3d00014a52894000529420100016a508066d50000180000000006022d500001800000000c80400062d4a25
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6430200014a10c09af78f16a4d00134a529140048f16a457bde3c5a9362d7e2d4a3d6bdf8b528f5af7da94a3d4c5b6a528f62d7da94a3d7bdf6a528f5ef7e2d4a3d
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128108669501) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6bdf4a51f4def7d2947d34c5b4a51f4c004806489b00134a1226e2d7d2947d302634a51a4df36800050f0262000da4c00050864837be601e2cd80000c864834c5a000143c098da94693
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef780789db7be6000db8def78f167d38b5e3c59f4daf78f167d36bde01e276e2d7e2d47d36bdf8b51f4def7da947d38b5f6a51f4daf7da947d34c5b8b51f4def7e2d47d3
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311804835795) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40936901430) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x781e2d8b52d4a5294a50801900018000), (unpackWindows 9 3 5 0x3df30262f7bdaf7c5af7cda98b40048000), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128108669501) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311804835795) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40936901430) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 2199907217
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1316da96a4d6cdf6a5a935f368003c2900136a5a9140048f16a450000000c8040005a96201000000006022d500001809b5400006013168003c29
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d9d2d4b3e9be74b52cf8098d2d4b36026201e2cda6f98078b3600014b10c0800052d4b266cde3c5a935f378f16a4d00000190c0800062d4b26
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145296935501) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d9da967d39be76a59f4c098da966930012019226c004d2c489b4c5a000143df36800050f9be78b52cf80000c864830001621920c0988003693
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9be6000db8df37e2d49db6cde01e276df3780789db7cdf4b5276d316e2d49db9be63c59f4d316d2d49db6cdf4b5276db37e2d49db
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394862741459) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394950552382) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x781e2d6a5b16a52d4a58801900018000), (unpackWindows 9 3 5 0x4df38b6604c5f37b66f7cda98b40048000), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145296935501) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394862741459) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394950552382) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 2199915217
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4cf56a450001ab3f585316cf53d294c5a000f4a53168f53d2900123d5a9162d5007a9d88b55a9ea76000c0f567d0000000006022d5000018000313d59f400000003201
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1316cf5653f0263ab3dbac0006ad4c270012019226c004d9fa89b4c5a3d594fc0003f464834c5a000143c098ea7ab36000167e8c08098807ab360000321920c0988003693
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a9eacfd007a9eac3d5a7a98f53d59e01900018000), (unpackWindows 4 3 5 0x26298b40048000), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 2199939217
noncomputable def c604tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5b293aed6ad6ca4ebb56b5a000f4a6ad68003d294c5a000f4a40004a4e2010001293ae962d5000018000000000601ad500001800000000c8040006a4eba5
noncomputable def c604tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f294a4e409bca52939ab5a3d62ed5b568f58bb58b6a3d62ed5b56ea4ebb58b6ba93aed5ad6ea4ebb50263293aed62daca4ebb5ab5ba93aed5ad68f58bb5
noncomputable def c604tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878723455925) c604tlll c604tllr
noncomputable def c604tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d6fa94a4e400b8f529398b6fa94a4e6adbea529394c6fa94a4e400bea52939026fa94a4e531bca529398b6f294a4e6adbca529396d6f294a4e5adbea52939
noncomputable def c604tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d6e01ea5840000064302026e01ea585adb807a961ab6e01ea5840048f58bc54c5b293af55b5b8f529398b6e3d4a4e6adb8f529390013293af15316ea4ebd5
noncomputable def c604tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845644044601) c604tlrl c604tlrr
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845705910585) c604tll c604tlr
noncomputable def c604trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2632949d7a2daca5275eab5b2949d79316ca5275e6d5b2949d780004a5275e00132949d79b56807ac366b5a01eb0daad6807ac36026201eb0d9ad6ca5275e
noncomputable def c604trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x321920c0003886483ab5a3d49d79b568f5275e8b6a3d49d7a2daea5275e00123d49d79316ea5275e6b5ba949d7aad6ea5275e6d5ba949d79ad68f5275e
noncomputable def c604trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111486814) c604trll c604trlr
noncomputable def c604trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b6b2949b2dad6ea526cb6b5b2949b2ead6ca526cb6d5b2949b2c004c9c489b4c5b294aaec098ca4e6934c5a000143c09880036930012019226d316ea52abb
noncomputable def c604trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ad680036ebab5a000dbadad6807a6cbab5a01e9b2db56807a6cbab5a3d49b2db568f526cb6d5ba949b2e2daea526cb6b5a3d49b2e2da8f526cb
noncomputable def c604trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943908914891) c604trrl c604trrr
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844285801743) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77349634) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7a1ea5a94a5294a4e938801900018000), (unpackWindows 8 3 5 0x8b6a04c5b56a62dab5ad6b40048000), c604t⟩
theorem c604tlll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlll.values = true := by
  decide +kernel
theorem c604tllr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tllr.values = true := by
  decide +kernel
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878723455925) c604tlll c604tllr (by decide +kernel) c604tlll_closed c604tllr_closed
theorem c604tlrl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlrl.values = true := by
  decide +kernel
theorem c604tlrr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlrr.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845644044601) c604tlrl c604tlrr (by decide +kernel) c604tlrl_closed c604tlrr_closed
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845705910585) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trll.values = true := by
  decide +kernel
theorem c604trlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trlr.values = true := by
  decide +kernel
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111486814) c604trll c604trlr (by decide +kernel) c604trll_closed c604trlr_closed
theorem c604trrl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trrl.values = true := by
  decide +kernel
theorem c604trrr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trrr.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943908914891) c604trrl c604trrr (by decide +kernel) c604trrl_closed c604trrr_closed
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844285801743) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77349634) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 2199947217
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32f537d36f8cbd5e9b5be32f50fd36f8cbd4d6b5be32f5006d6f8cbd436b5be32f54dad6f80261e9fa762af835be9d8abe136fa760098007e9d800000000602af50000180abe036fa7632f500036f8
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6430200133f73755357b7dcde500133f4fd040048fd3f414d5edf4fd040048fdcdd57e5f36b7ca5f978dadf297e5ed6b7ca53578003f290000000c8040004fdc2017e5e01b7ca5f97fa6df29
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501824227064) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9a80037930001c21920d357800050f0277e9fadcaafdb5beb72abf736fadc80000c86483027601fadcaafccdbee3e026be9fb8faafc8dbee3e0001e9fb89809a807ee3eabf2d6fb8faafd8dbeb72
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xabf2df4dfeeafccfd37fb4d5fe9fb3cd357b7d686f00133f5a1beafc8fd37fb7e5fe9f953df97b5be54f7e5f36f953df97807e54f00120192a6c004fb84a9b7e5e36f953c0048fd686f
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41557018515) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 129516290) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x3d3f4dbe6b7c36f803f4fdc9fa6df4c7e9fa6d9b5ad6b46d6806df70801900018000), (unpackWindows 6 3 5 0x2afc81357e5e9abc0048000), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501824227064) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41557018515) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 129516290) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 2199955217
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc083c3d3f0f7fc3d3c307f0c1000c3c030003040c3d
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ffccccf0f3fc3cc33333cc3bf30e030ccf333
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 2199987217
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b576a7a9e00000000c805b575e7a9e06d5c01ea7813175e7a9e04c5da9ea7813176b179e06d5dac5e7813175f179e0000000006022d500001806d5d7c5e781317007a9e0
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6430200017c10c0a2dacf53d398b6a3d4f4e4098cf53d3900123d62f14098e2f3d398b6b8bcf4e53168003d2900018be2e940004f58ba502633d62ed40988f53d39
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103776769) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1316800050f0262000da4c00060864834c5ba9eb1580000c8648300018b9920c004de7ac460013a9eb118098807ac360001ac5cc080006b17c260013ac5f119316de7ac56
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c5b7c5eb8d316eb17ae38b6a3d61d7c098cf5875f8b6b3d61d7c098e2f875f8b6b8be1d7c004df1789b0012019226c004df0489b0013ac5e26c0988f5875f
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41040184979) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99709698) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1a9eaf3d007a9eb03d6317c6b17be2f3d4c7a9e2f3be0801900018000), (unpackWindows 5 3 5 0x45b5026298b40048000), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103776769) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41040184979) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99709698) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 2203043217
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25e01d24d9f18807493600012948c080004a529260001494a4992f68003a298c5a000e8a62d5000018000000000601ed500001800000000c8040000064302
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4be23a4a519f188e929464be3494a519f18d2529468c63494a519f18ca529468c63294a518097ca529460013294a4f80048e9293e4be3294a518097d252946
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758831926) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c63294a32e318ca528cb00134949e6c097ca528cb4be3294a32c097800369300120191e6d2f6800050f0000321920c0004a464838c5a000143c004ca5279b
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c62000db4e31880036d34be201d232df1880748cb8c6201d232d2f88e928cb7c623a4a32e318d2528cb4be3494a32df18d2528cb025e3a4a32e3188e928cb
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40754292939) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411773634886) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d0749525294a401900018000), (unpackWindows 8 3 5 0x8c62f8c52f8812f8c5a97b40048000), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758831926) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40754292939) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411773634886) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 2206243217
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xabd436b5ba2af500036e8abd401b5ba009c0dba9d8000000006022f50000180027001ea76009c35ba9d8
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190c080048f53d610012dd4f5853578dadd290000000c8053178003d294d5e01b74a5357b5add29
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2952040994536) c609tll c609tlr
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26add4dfac004ea7aadb026a3d4dfad357b5ba54f4d5e01e953d3578dba54f0012dd5b15c004806489b4c5e000143c09880037930000321920c098807ab3e026a36eacf809ab5bab3e00013d5920c0048f56c47
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111651622) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd4f4d6e86dd007a6ea63d4dad68dad00da01900018000), (unpackWindows 6 3 5 0x9a81314d5e98bc0048000), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2952040994536) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111651622) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 2212659217
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30337c0cd3c307f0c1c0034000100304f0f0000c3c030fc3c300c1
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ecccfb030230c0bc3020000b0002ccf34f3cdfcf340302
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30cccc333c0cff033030cfc0330c0cf0033fccf80033300cf3033
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc03cf333fccccf0f3ff0cc33330f0cf3c333f0cf3333
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248883) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248883) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 2212739217
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fd3c307f0c1fc0f7f0f0fc007f030000c3c0303c3c000c1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff00ffccf80c330cccff03e0ccf803023cff7f3fd3c0f8f33e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 2215843217
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc03c0c333ccfbf33e0cccff0c100c0800c1000c3c0303c304333e
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 2222243217
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cff00f0cccff33e030ccf0f30ccfbf0c100c0800c1000c3c0303c304f33e
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 2228643237
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x946075a5c00078344c54e0001e4513153800024381d697174ca0d1451300000000000c0174ca000003005d32800d144c174ca45145130
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2574d145180a495d30000e0292574c345180a496984514518000969146061d096980000d18025a603451460000000000c401
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2585573988468) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc4189030095d1460753800090d130e6a00025144c39a80000315806020096914513184000044c560790000000c41808025700381d4e
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x95d13154e0c95d30d130a572574d144c295c00093158171b2574c0000283c02570000d3130002400c45c6c000044c39e27
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1442941187) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2585573739617) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x31581146000381131545144345100345144c0d13000c40000c0000), (unpackWindows 5 3 6 0x25a0095c95d3000240000), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2585573988468) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1442941187) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2585573739617) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 2228643297
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac5437bdfe138b00037f8ac5401bdfe138b006f7f80038f7fa6c00048fdbc5400000000602b150000180003837fa6c0004bfdbc54
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c3deff594d62f7bfca409c006ff59027037bfd653588003f29ac54f7bdfe138b3def7f80000000c8053588deff29
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342997198840) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1358800050f0012f7f99880000c8648300013f1920c09abdfedc600000190c080007a7e302026a01fb7180048dfe662
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9abfd38fb027001fadbc09c0dfeb6f0270f7fadbd3588dfe54f00120192a6c004fa7ea9b0000ff3389d358bdfe54f
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473292435) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66928497) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e9f9eff0dfe00fcff4def78def00de01900018000), (unpackWindows 5 3 5 0x138026a9ac40048000), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342997198840) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473292435) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66928497) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
