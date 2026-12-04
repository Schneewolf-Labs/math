import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c383M : Machine 4 := unpackMachine4 18844868657
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fc3803330cc30eff34c0ef038f0e
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc03ffccfcf3ffccc3f
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 18972868657
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bfcd0038c0e3337ccdf034f0dfc34fcd
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff3300fcc3f30cfc333c3bf0e00ccf33
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 19164868657
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd3038ccdf334fcdffc7c0dfcc40f1f3c7f0d
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fccf33fccc0f300ccc330c38f0efc3bc33
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3cfff3f00fcc3ff0fc0ff
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 20508868657
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c000f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c430fcfffc0303c0f0f03cfc
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c386tll c386tlr
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f0e000fc3c0e3ff34300e0cc38fccd3fc34f0cd3f03400f100fc4f00d3cc34f3cd
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 21788868657
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fcf3cd3ff34330e003c4f0cd3f0c4f3313fcc4fccd
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 23069188657
noncomputable def c388tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x128b2acaa88a6201b2aa0128806caa88a62cab2aa0002800048c00000000600a9280001808a4a0000602298800048c
noncomputable def c388tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a63653eaa2298bd4faa804a2f53eaa2298b14faa804a2fab2aa2298daacaa804a36ab2aa0128b14faa8
noncomputable def c388tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377464335016) c388tllll c388tlllr
noncomputable def c388tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2298b2ac4d404a3655aaa2298806c4d404a201b1350128bd56aa88a62c55aaa0128b156aa88a62f55aaa2298d956aa8
noncomputable def c388tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a2f53d350128b14f4d48a62f53d350128daac4d48a62fab1350128beac4d48a636ab1352298b14f4d4
noncomputable def c388tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79644247252) c388tllrl c388tllrr
noncomputable def c388tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79684762280) c388tlll c388tllr
noncomputable def c388tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x131480002818a636559350128d9564d401520000a06298bd564d404a3653d352298b1564d404a2c559350128bd564d4
noncomputable def c388tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2436562c53148d958b1945236562c531480038b10152000d85531480036159452000d85651480038b1
noncomputable def c388tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c388tlrll c388tlrlr
noncomputable def c388tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24ab562c5314aad58b19452ab562c6514a9f58b1945356562c400955958b14c52a7d62c400929f58b1
noncomputable def c388tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c52a7aacf6514d58ab3d0025562acf4003558ab3d4c52362acf65148d8ab3d0024362acf5314d58ab3d
noncomputable def c388tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 819505981) c388tlrrl c388tlrrr
noncomputable def c388tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311262726321) c388tlrl c388tlrr
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377492264148) c388tll c388tlr
noncomputable def c388trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2514d595645945236559140090d956454c5356559140092acab3d0024a7aacf5314aacab3d9452ab2acf53148d95645
noncomputable def c388trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9452362a3640092ad56454c52362a365314aad56454c52a7d5916514a9f56450024a7d5916514aad5645
noncomputable def c388trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2505659973) c388trlll c388trllr
noncomputable def c388trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9452ab2a36400929ea8d94c52ab2a365314a9ea8d94c53562a366514d58a8d90025562a366514a9ea8d9
noncomputable def c388trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a62fab149a298b2ac52604a2cab149a298806c5260000c53cc08000315691a000a01b1498128806c526
noncomputable def c388trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2460788953) c388trlrl c388trlrr
noncomputable def c388trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430118105) c388trll c388trlr
noncomputable def c388trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2298b15652604a2f53d49a298d94f52604a3653d498128b14f5268a636ab1498128daac5268a62c53d49a298bd4f526
noncomputable def c388trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc53e5280003eac94a00016ab2528128d9565268a62f559498128bd565268a63655949800032ac94a
noncomputable def c388trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79642846502) c388trrll c388trrlr
noncomputable def c388trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x243629f1d3148d8a7c794523629f1c000595694a0001653e528000315694a0000f55a5280000d8a797
noncomputable def c388trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24ab29f1d314aaca7c79452ab29f1e514a9ea7c794535629f1c009558a7c74c52a7a9f1c00929ea7c7
noncomputable def c388trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311262681031) c388trrrl c388trrrr
noncomputable def c388trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64289098) c388trrl c388trrr
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79656830246) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548167519037) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xb2acf5598ab2ad553eb56546cad94f7a9ec53ed563eac655801b156529eaab1436280018000), (unpackWindows 8 3 5 0x240946298ca294c5202a40028000), c388t⟩
theorem c388tllll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllll.values = true := by
  decide +kernel
theorem c388tlllr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlllr.values = true := by
  decide +kernel
theorem c388tlll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377464335016) c388tllll c388tlllr (by decide +kernel) c388tllll_closed c388tlllr_closed
theorem c388tllrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllrl.values = true := by
  decide +kernel
theorem c388tllrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllrr.values = true := by
  decide +kernel
theorem c388tllr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79644247252) c388tllrl c388tllrr (by decide +kernel) c388tllrl_closed c388tllrr_closed
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79684762280) c388tlll c388tllr (by decide +kernel) c388tlll_closed c388tllr_closed
theorem c388tlrll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrll.values = true := by
  decide +kernel
theorem c388tlrlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrlr.values = true := by
  decide +kernel
theorem c388tlrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c388tlrll c388tlrlr (by decide +kernel) c388tlrll_closed c388tlrlr_closed
theorem c388tlrrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrrl.values = true := by
  decide +kernel
theorem c388tlrrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrrr.values = true := by
  decide +kernel
theorem c388tlrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 819505981) c388tlrrl c388tlrrr (by decide +kernel) c388tlrrl_closed c388tlrrr_closed
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311262726321) c388tlrl c388tlrr (by decide +kernel) c388tlrl_closed c388tlrr_closed
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377492264148) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trlll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlll.values = true := by
  decide +kernel
theorem c388trllr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trllr.values = true := by
  decide +kernel
theorem c388trll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2505659973) c388trlll c388trllr (by decide +kernel) c388trlll_closed c388trllr_closed
theorem c388trlrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlrl.values = true := by
  decide +kernel
theorem c388trlrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlrr.values = true := by
  decide +kernel
theorem c388trlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2460788953) c388trlrl c388trlrr (by decide +kernel) c388trlrl_closed c388trlrr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430118105) c388trll c388trlr (by decide +kernel) c388trll_closed c388trlr_closed
theorem c388trrll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrll.values = true := by
  decide +kernel
theorem c388trrlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrlr.values = true := by
  decide +kernel
theorem c388trrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79642846502) c388trrll c388trrlr (by decide +kernel) c388trrll_closed c388trrlr_closed
theorem c388trrrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrrl.values = true := by
  decide +kernel
theorem c388trrrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrrr.values = true := by
  decide +kernel
theorem c388trrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311262681031) c388trrrl c388trrrr (by decide +kernel) c388trrrl_closed c388trrrr_closed
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64289098) c388trrl c388trrr (by decide +kernel) c388trrl_closed c388trrr_closed
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79656830246) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548167519037) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 23069508657
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f00308330e0fc38fccd3cf3400f13ccc4ff313c334ffcd
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 23069828657
noncomputable def c390tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9dea01c62c277a80038b0adea000e2c0002800048c00000000600a9280001800000a798600002a9e648c
noncomputable def c390tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a67162aef277a8d8abbcadea362aef2b7ac6318b09dea38c62c2b7a8e318b09deb18c62c0a998d8abbc
noncomputable def c390tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987821308080) c390tlll c390tllr
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd6f18b2aa6f5b8e2caa94cef18b2aa6f5b806caa90152f53e66533b806caa94cee38b2aa405480036150000000ca040003cc3281adeaa7aaef2b7ac58abbc2a66a7aaef277aa9eabbc01520000a04054b14f999
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2713015856060) c390tll c390tlr
noncomputable def c390trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cef18c595533b8e31655bd6e38c595533b8071655bd6ec53eaa533bbd4faa9bd6ef53eaa6f5b8071655
noncomputable def c390trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xadea38b1578a998e2c55e9dea38b1578002b14f5260000c53cc080003d4f302000a01b1498002bd4f526
noncomputable def c390trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254450853461) c390trll c390trlr
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd6ea7a9f5ef5bc58a7d74ceea7a9f5c054a9ea7cf0000a7a9e5c054c58a7cf4cef1629f5eb7abd4f55e2a66f53d57a77abd4f55e9deac53d57a77ac62c55eadeb18b1578a99b14f55eadeac53d5780000d8a797
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728473191774) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321693674153) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x23188e3100e2f53d8a7c62c1c5801b14f5458a1b14a7980018000), (unpackWindows 8 3 5 0xbd6e99deb7acef52a6602a40028000), c390t⟩
theorem c390tlll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlll.values = true := by
  decide +kernel
theorem c390tllr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tllr.values = true := by
  decide +kernel
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987821308080) c390tlll c390tllr (by decide +kernel) c390tlll_closed c390tllr_closed
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2713015856060) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trll.values = true := by
  decide +kernel
theorem c390trlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trlr.values = true := by
  decide +kernel
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254450853461) c390trll c390trlr (by decide +kernel) c390trll_closed c390trlr_closed
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728473191774) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321693674153) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 23069988657
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c03f30ffcc03330000c3f030ff0c3f330
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c43c3c3c0c7fff00f3c3fcf0fcfc0303c
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c391tll c391tlr
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc330e0fc380f023ff3403020030803cd03334fccd003c403313ccc4ff313c334f3cd
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 23070148657
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e030fc00c20300803020cc38f3cd3ff34f0cd3fcc400f13f3340002
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 23070628657
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fcffcd003c8330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 23070948657
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc330e0c0383c0e0fc38f3cd3ff34f0cd3fcc400f13f33400f2
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 23071428657
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff03ffc0c0f3f3f0fffc03c3cff3c3ff30fc3c3fc30000c3f030fccc003f0
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e030fc00f23cf34ffcd0cc380ff13c334ff313f0c4f331003c4fccd
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 23071588657
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc4fc313ccc43cfc0c0f03c3c0c3f0f031
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c396tll c396tlr
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f0e000fc3c0e003c8300e0cc38f3cd3c334fccd3cc3403f13c034fc0d3fc34ffcd
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23071748657
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc380c3f00fc80ff20cc38f3cd3ff34f0cd3fcc400f13f33400f2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 24412868657
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3c30f3c3c0cf3cf0ffc033000c3c30fcc003c
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff103c4cf1f3c7c313cc7ffcf3f03fc30c7f31
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38f0e0038c0ef03bccd3f37f0df034f0d3337fcd
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3000c0c300fc0ff
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 24604868657
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c30c38f0eff34c0ef03bf0e
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30ffc3f0cfccff
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 24732868657
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3bf0e000fc0e3f37fcd303830e
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 24924868657
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc380030c0c30eff34c0ef038f0e
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 25052868657
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3030fcffcd0cc383f0e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 25116868657
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d03c7cf1f0c4f31fcc7ff1
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e3c3bf0e0038c0ef334fcdff37c0e
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 25180868657
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc3f0e0f038330e003ccf3cd3ff34f0cd3fcc400f13f334300e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 25244868657
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd3038ccdf334fcdffc7c0dfcc40f1f3c7f0d
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fccf33fccc0f300ccc330c38f0efc3bc33
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f00fcc3ff0fc0ff
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 25372868657
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e3c3bf0eff34c0e3337ccd3f37c0e
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 25436868657
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0efc38033303bc0ef334fcdff3430e
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 25564868657
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c3bf0e00cfc0e3f37fcd303830e
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 227908657
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdf0340cdf0c4cfc3ff00f1ffc3cf03fc3c3000c0c3033c0c3c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f8f3efcf83fef0f803e30fbfcd0f34fcd0c0833e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 611908657
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08fcdff37ccdf037f0d33343cd
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030ff3ef0f833e3cf8003
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 867908657
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccdf0c7cfcfff00f130f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff8c3ef0fbfcd0f34fcd0c0833e
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1251908657
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c3cf0c40f1f3c0ff000c3c3033c3ff0
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33cfbf3e03cc3020f34fcdff3433e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 100708657
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7ffcf0c7f3cf0f0f3cf3f3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3efcfbc3e0c08c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 164708657
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c7cfcf0f0f3cfcf3ffc
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf337c0d03c7cf1ffc7f0d
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3eff3430230f833e
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 228708657
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3efcfbc3e0c08c3e0cfbfcd0f34fcd3337ff1f037f0df334002
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 420708657
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfbf3ef0f830230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 484708657
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c7cfcf0f0f3cfcf3ffc
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337f0df3c7ff1f0340cd
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3eff3430230f833e
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 548708657
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3efcfbc3e0c08c3e0cfbfcd0f34fcd3337ff1f037f0df334002
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 612708657
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfbf3ef0f830230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 740708657
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7f3c30f3c3c3cf3cfc
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337f0df3c7ff1f0340cd
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcfbc3eff3430230f833e
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 804708657
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7ffc3cf3f3cf3f0c31
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c421tll c421tlr
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf3efcfbc3e0c08c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1060708657
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0df3c43f1ffc7f0d
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcfbc3eff3430230f833e
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1124708657
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3ef0f830230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1188708657
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c424tll c424tlr
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff3e00cc33e30fbc3e3cf83023f37fcdf337c0dfc34ccd0f340c2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1252708657
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c425tll c425tlr
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc03303ccf3ef0f833efcf83023f37fcdf337c0dfc34ccd0f34c3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 229508657
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337c0df0c40f1c3c40cd
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efccb03e30fb3323f37fcd0cc8f32
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0f0feccf8f3efcfb3fe
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 869508657
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccdf0c7cfcfff00f130f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff8c3ef0fbfcd0f34fcd0cc833e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 102308657
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c3fc3ff000f0cf000c3c30fcc3cf0
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc7cfc0cf0f3cfcf3ffc
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdfc34ccdf337ff133c7cf13fc7c0d
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3eff3433230f833e
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 166308657
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f37f0d0037c0d0c34ccd
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3e00c833230f833e
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 230308657
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc7cfcf0f0f3cfcf3ffc
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f340cdffc7c0dfc34ccd
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3e0cc803e30f833e
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 422308657
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7ffcf0c7f3cf0f0f3cf3f3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e0cc8c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 486308657
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7c310cc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e0cc8c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 550308657
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cfbf3ef0f833230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 614308657
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c434tll c434tlr
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cf3ef0f833efcf83323f37fcdf337c0dfc34ccd0f34c3e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 742308657
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3ef0f833230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 806308657
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7cfcf0f0f3cfcf3ffc
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0d3037c0d3c340cd
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3e0cc803e30f833e
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 870308657
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3ef0f833230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1062308657
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0df3c43f1ffc7f0d
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3eff3433230f833e
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1126308657
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0df3c43f1ffc7f0d
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3eff3433230f833e
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1190308657
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c440tll c440tlr
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff3e03cc33e30fbc3e3cf83323f37fcdf337c0dfc34ccd0f343f2
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
