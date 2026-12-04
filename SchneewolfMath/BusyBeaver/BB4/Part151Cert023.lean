import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2417M : Machine 4 := unpackMachine4 10270796677
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf18b2f24003d62cbc92a4e000d854a9380002810000000ca04003b24abb901ef2ac62c007bc6318b001ef58c62c0002800048c00000000601272800018001ee364aaa007bb2558b0
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158b247c0004aac91f015201b247c0028d925260000c929c5c000462c91f00011648e08054800038200012538e08003cab165d000f18c5974003d63165d000ec9559740005592382
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017826249) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x64aa364a558d6318c632ab2b16462c00d8c9280018000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017826249) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 10277196677
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28d97a2d000ecbd32e4000000328101f2365e340a9380002812a4e000d85407cde318b001f2cbc62c0002800048c00000000601272800018001f318c62c0055806cbc8
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x118b247c0005e2c91f000a364969800032f4717015201b247c054800038200017a38e08003de31665000f78b3324003c631665000ecbc59940004592382
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013107913) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x6cbb2f465e378c6318de2c8c5801b00018000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013107913) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 10280396677
noncomputable def c2419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df3c7ff1f037f3130c7c313cc40f1
noncomputable def c2419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2419tll c2419tlr
noncomputable def c2419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3efccbcf2ffc8032f334fcdff37c32
noncomputable def c2419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffef0fbf3ef3f8c0f
noncomputable def c2419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2419trl c2419trr
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2419t⟩
theorem c2419tll_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tll.values = true := by
  decide +kernel
theorem c2419tlr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tlr.values = true := by
  decide +kernel
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2419tll c2419tlr (by decide +kernel) c2419tll_closed c2419tlr_closed
theorem c2419trl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419trl.values = true := by
  decide +kernel
theorem c2419trr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419trr.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2419trl c2419trr (by decide +kernel) c2419trl_closed c2419trr_closed
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 10283596677
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0dfcc40f130c7c313cc7cf1
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbf32f3cbff230cbc323f37fcd00c8f32
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffef0fbf3ef3f8c0f
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 10293196677
noncomputable def c2421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf130c7c31f3f0ffcfff0f31
noncomputable def c2421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2421tll c2421tlr
noncomputable def c2421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200fbc32fccbcf23f37fcdfc34ccdf334032
noncomputable def c2421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ff3fbffef0f8f3efcf8c0f
noncomputable def c2421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2421trl c2421trr
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2421t⟩
theorem c2421tll_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tll.values = true := by
  decide +kernel
theorem c2421tlr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tlr.values = true := by
  decide +kernel
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2421tll c2421tlr (by decide +kernel) c2421tll_closed c2421tlr_closed
theorem c2421trl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trl.values = true := by
  decide +kernel
theorem c2421trr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trr.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2421trl c2421trr (by decide +kernel) c2421trl_closed c2421trr_closed
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 10299596677
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c0d3c37f0df3c7ff13cc7f3103c4c0d
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbf3effc803e30f80f2f3cbc32ff34032fcc83f2
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ffbffe33fbcfe0ff800f
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 11585996677
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ebe8e6edd100014666e86ebe806edd10000000ca0400bba8c5e42ace0000a04ab380037155f7739ce6e17dd80739b85f7639ce6e0002800058c0000000060167280001805f76000e6e00043a8ccc0
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d639ba9dc175ce6ea77002f37518bc055806ea1f000a37518bc0003a8c85f0001464100c1758dd4eb205d73753acaebece7376dbafa01cddb6ebe8e7376d01560000e080003a8c817
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3212315127249) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137506ea4e731ce601ce7370e6e00dcea300018000), (unpackWindows 7 3 5 0x175f400b82eb0156559c0028000), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3212315127249) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 11649996677
noncomputable def c2424tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16de5d4cb005b637532c17dd8dd4cb0023797532c17d9800058c000000006016728000180000a000163008d8dd4cb0
noncomputable def c2424tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5a6c851790169e5d45e45f6797517901698dd45e40236c8532c016db214cb05f76c8532c17d98dd45e4
noncomputable def c2424tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1640113196208) c2424tlll c2424tllr
noncomputable def c2424tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9afaea666e66be80039b9002cea666e4ab380037152ace0000a066b380002810000000ca066b38003715
noncomputable def c2424tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10ea65db400b428cdc19afb0a337066beba8cdc19afb0a666e40043a8cdc1002cea33704004428cdc1
noncomputable def c2424tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3022625209) c2424tlrl c2424tlrr
noncomputable def c2424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638985188836) c2424tll c2424tlr
noncomputable def c2424trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xecd601bbb4bb358000382b4d601bbb4a6bec29976d9afaea65db4004429976d002d0a65db40558000382
noncomputable def c2424trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xecd601ba87c055806ea1fb4d601ba87c0005190403ecd74cbbb4ad35d190ed2ecd74643b480003a8c817
noncomputable def c2424trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3106824974034) c2424trll c2424trlr
noncomputable def c2424trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cea3213c169b21462f5f66c8518bc169e5d462f000a37518bc1698dd462f5f6637518bd7d9e5d462f
noncomputable def c2424trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xecd746429dfb35d32ea77b4d746429dc0005190b5b002d0a3213e6bec28c84f00014cbad6ed35d32ea77
noncomputable def c2424trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2662538463311) c2424trrl c2424trrr
noncomputable def c2424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87223075) c2424trl c2424trr
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3014236013) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8532ea6590a65d41ba94642997006e8518ea300018000), (unpackWindows 12 3 5 0x9afa00597d982d3ecd769ac05580089ace559c0028000), c2424t⟩
theorem c2424tlll_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlll.values = true := by
  decide +kernel
theorem c2424tllr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tllr.values = true := by
  decide +kernel
theorem c2424tll_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1640113196208) c2424tlll c2424tllr (by decide +kernel) c2424tlll_closed c2424tllr_closed
theorem c2424tlrl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlrl.values = true := by
  decide +kernel
theorem c2424tlrr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlrr.values = true := by
  decide +kernel
theorem c2424tlr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3022625209) c2424tlrl c2424tlrr (by decide +kernel) c2424tlrl_closed c2424tlrr_closed
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638985188836) c2424tll c2424tlr (by decide +kernel) c2424tll_closed c2424tlr_closed
theorem c2424trll_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trll.values = true := by
  decide +kernel
theorem c2424trlr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trlr.values = true := by
  decide +kernel
theorem c2424trl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3106824974034) c2424trll c2424trlr (by decide +kernel) c2424trll_closed c2424trlr_closed
theorem c2424trrl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trrl.values = true := by
  decide +kernel
theorem c2424trrr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trrr.values = true := by
  decide +kernel
theorem c2424trr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2662538463311) c2424trrl c2424trrr (by decide +kernel) c2424trrl_closed c2424trrr_closed
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87223075) c2424trl c2424trr (by decide +kernel) c2424trl_closed c2424trr_closed
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3014236013) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 11713996677
noncomputable def c2425tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x92ec6324f10931d8405a9c931da405a9c931c6325a9c931c18e7e84931c7125a9c931d5405a9c3ea418e4248466c000160c92e4000160c7a640000600000000006000e1400006000014000160c92ec7124e58
noncomputable def c2425tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x5b2491676c129247218eb9492491676c1107c7215ca5107c71252595af400354655b2400372a95af400032317e74000180d161c0031c15161c0000a0192ed8404f1092eda404f1000000030a015a8c0033639
noncomputable def c2425tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10096750907152) c2425tlll c2425tllr
noncomputable def c2425tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x85260278ed149260278ed15b260278ed15b259278ed185249278ed149259278ed185259278ed149249278ed15b2604476c1852604476c1852594476c1492594476c15b2594476c1492604476c15b249278ed1
noncomputable def c2425tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x362c0000e02722c0000e02852602768ed492602768ed5b2602768ed0a2c0000e02852592768ed492592768ed5b2592768ed852492768ed492492768ed5b2492768ed292592768ed292602768ed
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2827315800301) c2425tlrl c2425tlrr
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9149506549441) c2425tll c2425tlr
noncomputable def c2425trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xb1010038eb53b4930201093b49302010a2309302009223093028eb6230930200913b493028eb4b3093028eb41aa93020090b3093028eb400c7aca00209163e428eb418e464a00510ae92da0108b309302
noncomputable def c2425trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x1a4084938eb4b30808f000184084938efc00c64770001a4048535a8c916606f00210ae6c7f92e47122c2f00147122c2f466c7122c2f722c18e241f0a2c18e241f362c18e241f0001736282300018404853
noncomputable def c2425trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 152444951) c2425trll c2425trlr
noncomputable def c2425trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x2926044611f5b25944611f8525944611f2925944611f0001840850b0001a40850b4925944611f8eb41aa80f75b2491660e7852491660e7292491660e7931d84088b7931da4088b7492491660e7931c63288ff
noncomputable def c2425trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x8eb53b4812701093b4812700513b481278eb62308127010a230812700913b48127005223081278eb4b3081270108b3081270050b3081275b26044611f8526044611f0090b30812700922308127
noncomputable def c2425trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5026726830367) c2425trrl c2425trrr
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10109635823799) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9825811642938) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 2 7 0x20446511a4061015404ed063288c0b3042b81aa809d927249c7212458712063800c000c000), (unpackWindows 22 2 7 0x85256c94924a49931c0428efd6bd92e63ad00916a3107d19b0051c8b362c28b00205870014000), c2425t⟩
theorem c2425tlll_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tlll.values = true := by
  decide +kernel
theorem c2425tllr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tllr.values = true := by
  decide +kernel
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10096750907152) c2425tlll c2425tllr (by decide +kernel) c2425tlll_closed c2425tllr_closed
theorem c2425tlrl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tlrl.values = true := by
  decide +kernel
theorem c2425tlrr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tlrr.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2827315800301) c2425tlrl c2425tlrr (by decide +kernel) c2425tlrl_closed c2425tlrr_closed
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9149506549441) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trll_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trll.values = true := by
  decide +kernel
theorem c2425trlr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trlr.values = true := by
  decide +kernel
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 152444951) c2425trll c2425trlr (by decide +kernel) c2425trll_closed c2425trlr_closed
theorem c2425trrl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trrl.values = true := by
  decide +kernel
theorem c2425trrr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trrr.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5026726830367) c2425trrl c2425trrr (by decide +kernel) c2425trrl_closed c2425trrr_closed
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10109635823799) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9825811642938) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 11905996677
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1040ca0575cddd2bb02ace0000a040000003281000a0001630002b20858c0000000060167280001800000c82060175c8dd2bb0
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1572bba55c055806e91f000a37498bc002ddd262f01572642a8800049904032aeae933304ababa5776501560000e080003a4c817
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735378945813) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d2bddd21ba52642577006e7498c8200018000), (unpackWindows 5 3 5 0x15750156559c0028000), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735378945813) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 12033996677
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38dd2aa1000f774aa84ab380037152ace0000a040000003281000f2642a8407a806ebc801eacbbaf20002800058c00000000601672800018001eae932f0007abaeebc8
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xebba47c0028dd262f0000e93205c055806e91f0000cbba47c0003a483820001264100c0558000382000e375dd54003ddd77550000c820e080005dd2403
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016690517) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbbae375e4cbddd21ba52641d7732ee00dce9300018000), (unpackWindows 5 3 5 0xab2ace001c0028000), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016690517) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 12289996677
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1339bb764004e66edd92ace000dc54ab380002810000000ca04004ba8cdc102774cce6e009dce739b8027799ce6e0002800058c000000006016728000180027637532c009dba999b8
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x14cbac9c0028dd462f000139bac9c0003a8c817015601ba87c000666eb270001375920c05580003820001464120c004d33376d001339cddb4004e67376d0012ea65db400065d6483
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1295183321) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x75323752999e6739ce74cbb3374e6e00dcea300018000), (unpackWindows 5 3 5 0xab0012559c0028000), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1295183321) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 12353996677
noncomputable def c2429tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13dde5d99b84f7601bb3413dd8dd99b84f7799ce6e13ddbb339b84f7737666e13dd80739b84f7639ce6e0002800058c0000000060167280001804f76000e6e13ddce739b8
noncomputable def c2429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x27a39bb74409ece6edd1027b37536c409ee5d4db1027a01bb74400000032812ace000dc553ddbb2ecd04f7739bb3413dde66ecd02ace0000a0409e8dd4db1
noncomputable def c2429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1365143645392) c2429tll c2429tlr
noncomputable def c2429trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12ea33b080048dd4eda027b3765db409ee5d976d01560000e0809ee67376d027aeccddb409e8e7376d027aecbb74409e807376d027b39cddb409e8dd976d
noncomputable def c2429trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1399ba9dc004bb2ea77000a37518bc0048e6ea77001339ba9dc055806ea1f00013752c9c0003a9648300139753b6800051904830000ea3205c00065d4b27
noncomputable def c2429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289572058) c2429trl c2429trr
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42654428625) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x197666ec8dd9cba937506ea3b33cce739cc7398073765d99ba7370e6e00dcea300018000), (unpackWindows 6 3 5 0x9e80ab0012559c0028000), c2429t⟩
theorem c2429tll_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tll.values = true := by
  decide +kernel
theorem c2429tlr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tlr.values = true := by
  decide +kernel
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1365143645392) c2429tll c2429tlr (by decide +kernel) c2429tll_closed c2429tlr_closed
theorem c2429trl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trl.values = true := by
  decide +kernel
theorem c2429trr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trr.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289572058) c2429trl c2429trr (by decide +kernel) c2429trl_closed c2429trr_closed
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42654428625) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 12609996677
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab380037152d76374b2c4ab380002810000000ca040003209281000b2642a92bbc806ebc8000000006016728000180000a0001632bbcbaeebc8
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16aebba5bc055806e91f000a37498bc002ddd2657016ae93370800049904832d76375dd94b5dddd776501560000e080003a4c817
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781111340209) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eeb8dd7bba4374a4c83aee00dce9300018000), (unpackWindows 6 3 5 0xb5d80b50156559c0028000), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781111340209) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 12673996677
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1560000e08003c990a25000f0a4a894003ca92a252ace0000a040000003281000000006016728000180000a0001630ab38003715
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd262f015601ba47c000321491f0001495247c0004a9248300014924e08000499048300010a4920c0003a4c817
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52466562) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x292a321495250a486e9499000dce9300018000), (unpackWindows 4 3 5 0x156559c0028000), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52466562) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 14273996677
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30340cd30f3c3103c7cf03fc3c3000c0c3033c3ff0
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0c0c03f0cffc3203c8fcdf3343cdff343f2
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 14593996677
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33400f13c337f031fffc0303c0fcc43ff03cfc3f3f0fc3c00030fc0c0f0f00cfc0fff0
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfc0c32fff34f0320ff34f3cdfcf340fcd3ff340f03
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 14913996677
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf0c40f1f034ff0ffc0cf000c3c30f3c0c3c
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33c8ff23f37fcdf0c8333
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 15169996677
noncomputable def c2435tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f0fcfc3f0f0000c3f0303c3c033f0
noncomputable def c2435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3340cf13c337f031fffc0303c0fcf000f1
noncomputable def c2435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2435tll c2435tlr
noncomputable def c2435trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcbffcd3c0c83fcd3cf37f3cd03f34ffcd
noncomputable def c2435trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f03ccc333f3ccfc0f3f
noncomputable def c2435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2435trl c2435trr
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2435t⟩
theorem c2435tll_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tll.values = true := by
  decide +kernel
theorem c2435tlr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tlr.values = true := by
  decide +kernel
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2435tll c2435tlr (by decide +kernel) c2435tll_closed c2435tlr_closed
theorem c2435trl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435trl.values = true := by
  decide +kernel
theorem c2435trr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435trr.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2435trl c2435trr (by decide +kernel) c2435trl_closed c2435trr_closed
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 15233996677
noncomputable def c2436tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0fcf0ff3c033f00fcc0f0f0000c3f0300ccc3f0f0
noncomputable def c2436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd003c4330d0fc34303c0ffc0fff0fffc3f031
noncomputable def c2436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2436tll c2436tlr
noncomputable def c2436trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c8ffcdfff34f032fcf340fcd0333433cd3cf343fcd
noncomputable def c2436trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33f03ccc0c3f0ccfff33f
noncomputable def c2436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c2436trl c2436trr
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2436t⟩
theorem c2436tll_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tll.values = true := by
  decide +kernel
theorem c2436tlr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tlr.values = true := by
  decide +kernel
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2436tll c2436tlr (by decide +kernel) c2436tll_closed c2436tlr_closed
theorem c2436trl_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436trl.values = true := by
  decide +kernel
theorem c2436trr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436trr.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c2436trl c2436trr (by decide +kernel) c2436trl_closed c2436trr_closed
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 15297996677
noncomputable def c2437tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0ff3c033f03cfc3f0f0000c3f0303c3c0fcf0
noncomputable def c2437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf34f0cdfc337f0313ffc3fff00c0f000f1
noncomputable def c2437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2437tll c2437tlr
noncomputable def c2437trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf03203cccffcdfcf340fcd0ff37ffcd
noncomputable def c2437trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f03fcc333f3ccfc0f3f
noncomputable def c2437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2437trl c2437trr
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c2437t⟩
theorem c2437tll_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tll.values = true := by
  decide +kernel
theorem c2437tlr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tlr.values = true := by
  decide +kernel
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2437tll c2437tlr (by decide +kernel) c2437tll_closed c2437tlr_closed
theorem c2437trl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437trl.values = true := by
  decide +kernel
theorem c2437trr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437trr.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2437trl c2437trr (by decide +kernel) c2437trl_closed c2437trr_closed
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 15361996677
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0c8ccdf33433f33c7c3103c4c3c00c3c30f0f3cf1
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 16641996677
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f33cbcf2f0ffccdf034ccdf0c4030f0c0c3c03c7c32
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 17985996677
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4c3c00c3c30c0f3c31
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcc330cbc32330c33f
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 18049996677
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cdc3c700dc337031f0c7c3000c0c3030f00f1
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30c33fccfcf03fc0c303300fc03cc0ccc3
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 18305996677
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff00ccc3f0c8cf2f3cbcc3
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 18625996677
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cfc3233cc33f3337c3103c4c3c00c3c30f0f3ccd
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 18689996677
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 19009996677
noncomputable def c2445tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400f1033c43f3c000c3f0300c0f3f031
noncomputable def c2445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8ffcdfff340fcd0cf34f3cdfcf343fcd
noncomputable def c2445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2445tll c2445tlr
noncomputable def c2445trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f3fcfcff0f33ffc80f333c3cc33f3
noncomputable def c2445trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33ffffcc333f3ccfc0f3f
noncomputable def c2445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c2445trl c2445trr
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2445t⟩
theorem c2445tll_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tll.values = true := by
  decide +kernel
theorem c2445tlr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tlr.values = true := by
  decide +kernel
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2445tll c2445tlr (by decide +kernel) c2445tll_closed c2445tlr_closed
theorem c2445trl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445trl.values = true := by
  decide +kernel
theorem c2445trr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445trr.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c2445trl c2445trr (by decide +kernel) c2445trl_closed c2445trr_closed
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 20485196677
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1ff3f3f0310f3f3f0fc033f0fcfcfc0f3c0f00c0f3f030000c3c030303c0f0fc
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33f3cc3bf00e0cc3bf30e3c0c8f0cdfc334f3f1fc3c433f1fcfc7f032
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 20488396677
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f031003c4fcfc0f3f33cfcff3f00cfc333f0303c000c3f030cc0f3ccfc
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ffcc38333fcccfc330eccc3bf0cdf03c4f0cd3c0c8f30e
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 20491596677
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1baa800050d2a4e000e05400000032810153755f3a0a9380002810000e98ca04002e5d348c000a385da9000065d3180000000006012728000180000a00012300568157ce8
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b74002af5ca9d2aeabd7015a01c35780005f2e997015201c2e7ca9d2af9aba2b74000eb093aadd57565000aabe5cd53aa815756501520000e08054df2ed4e
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716150565) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x157cdd5702af974c0385f2e55d400280018000), (unpackWindows 7 3 5 0x56e8a9d00ad0152549c0028000), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716150565) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 20501196677
noncomputable def c2449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf003c30f3c3c03c3cf000c3c30fcc3ff0
noncomputable def c2449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c2449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2449tll c2449tlr
noncomputable def c2449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffcbc323ccbf323f37fcdfc34ccdf334c32
noncomputable def c2449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff33bfcef038f0efc38c3f
noncomputable def c2449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2449trl c2449trr
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2449t⟩
theorem c2449tll_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tll.values = true := by
  decide +kernel
theorem c2449tlr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tlr.values = true := by
  decide +kernel
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2449tll c2449tlr (by decide +kernel) c2449tll_closed c2449tlr_closed
theorem c2449trl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449trl.values = true := by
  decide +kernel
theorem c2449trr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449trr.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2449trl c2449trr (by decide +kernel) c2449trl_closed c2449trr_closed
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 20504396677
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3223281000a374d690a9380002810000000ca04002800048c00000000601272800018000014644600002d19148c
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54806e99f015601ba938000328c8970000ea3225c054b28ca46000b46518940028dd462d01520000e08054ba8ca46
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726789011221) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ba946528c8806e7518ca300018000), (unpackWindows 4 3 5 0x152549c0028000), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726789011221) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 20507596677
noncomputable def c2451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf130c7c31f3f0ffcfff0f31
noncomputable def c2451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2451tll c2451tlr
noncomputable def c2451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2003bc32fccbcf23f37fcdfc34ccdf334032
noncomputable def c2451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff33bfcef038f0efc38c3f
noncomputable def c2451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2451trl c2451trr
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451tll_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tll.values = true := by
  decide +kernel
theorem c2451tlr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tlr.values = true := by
  decide +kernel
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2451tll c2451tlr (by decide +kernel) c2451tll_closed c2451tlr_closed
theorem c2451trl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451trl.values = true := by
  decide +kernel
theorem c2451trr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451trr.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2451trl c2451trr (by decide +kernel) c2451trl_closed c2451trr_closed
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 20510796677
noncomputable def c2452tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2452tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c2452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2452tll c2452tlr
noncomputable def c2452trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c2452trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3fff3803f3c3bf0ef338c3f
noncomputable def c2452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2452trl c2452trr
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2452t⟩
theorem c2452tll_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tll.values = true := by
  decide +kernel
theorem c2452tlr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tlr.values = true := by
  decide +kernel
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2452tll c2452tlr (by decide +kernel) c2452tll_closed c2452tlr_closed
theorem c2452trl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452trl.values = true := by
  decide +kernel
theorem c2452trr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452trr.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2452trl c2452trr (by decide +kernel) c2452trl_closed c2452trr_closed
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 20517196677
noncomputable def c2453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c2453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2453tll c2453tlr
noncomputable def c2453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c2453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c2453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2453trl c2453trr
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2453t⟩
theorem c2453tll_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tll.values = true := by
  decide +kernel
theorem c2453tlr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tlr.values = true := by
  decide +kernel
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2453tll c2453tlr (by decide +kernel) c2453tll_closed c2453tlr_closed
theorem c2453trl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453trl.values = true := by
  decide +kernel
theorem c2453trr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453trr.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2453trl c2453trr (by decide +kernel) c2453trl_closed c2453trr_closed
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 20520396677
noncomputable def c2454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c2454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2454tll c2454tlr
noncomputable def c2454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c2454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c2454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2454trl c2454trr
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2454t⟩
theorem c2454tll_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tll.values = true := by
  decide +kernel
theorem c2454tlr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tlr.values = true := by
  decide +kernel
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2454tll c2454tlr (by decide +kernel) c2454tll_closed c2454tlr_closed
theorem c2454trl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454trl.values = true := by
  decide +kernel
theorem c2454trr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454trr.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2454trl c2454trr (by decide +kernel) c2454trl_closed c2454trr_closed
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 20523596677
noncomputable def c2455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c2455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2455tll c2455tlr
noncomputable def c2455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c2455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c2455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2455trl c2455trr
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2455t⟩
theorem c2455tll_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tll.values = true := by
  decide +kernel
theorem c2455tlr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tlr.values = true := by
  decide +kernel
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2455tll c2455tlr (by decide +kernel) c2455tll_closed c2455tlr_closed
theorem c2455trl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455trl.values = true := by
  decide +kernel
theorem c2455trr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455trr.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2455trl c2455trr (by decide +kernel) c2455trl_closed c2455trr_closed
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 20533196677
noncomputable def c2456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c2456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2456tll c2456tlr
noncomputable def c2456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c2456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c2456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2456trl c2456trr
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2456t⟩
theorem c2456tll_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tll.values = true := by
  decide +kernel
theorem c2456tlr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tlr.values = true := by
  decide +kernel
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2456tll c2456tlr (by decide +kernel) c2456tll_closed c2456tlr_closed
theorem c2456trl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trl.values = true := by
  decide +kernel
theorem c2456trr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trr.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2456trl c2456trr (by decide +kernel) c2456trl_closed c2456trr_closed
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 20536396677
noncomputable def c2457tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3223281000a374d690a9380002810000000ca04002800048c00000000601272800018000015644600002d59148c
noncomputable def c2457tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54806e99f015601bab3800032ac8970000eab225c054b2acac6000b56558940028dd562d01520000e08054baacac6
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726789011221) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bab5656ac8806e7558cab00018000), (unpackWindows 4 3 5 0x152549c0028000), c2457t⟩
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tl.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tr.values = true := by
  decide +kernel
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726789011221) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 20539596677
noncomputable def c2458tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2458tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc37cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c2458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2458tll c2458tlr
noncomputable def c2458trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cf83f2ffc8c3ef0cbf32f334fcdff37cf2
noncomputable def c2458trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ff8ffe03f8cfef3fbffe
noncomputable def c2458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2458trl c2458trr
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458tll_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tll.values = true := by
  decide +kernel
theorem c2458tlr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tlr.values = true := by
  decide +kernel
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2458tll c2458tlr (by decide +kernel) c2458tll_closed c2458tlr_closed
theorem c2458trl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458trl.values = true := by
  decide +kernel
theorem c2458trr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458trr.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2458trl c2458trr (by decide +kernel) c2458trl_closed c2458trr_closed
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 20542796677
noncomputable def c2459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc33f0f3c30f3c3cfcf3cf00fc3f3000c3c3003c3ff0
noncomputable def c2459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc34ccd0fc7ff1f037f3103c7ffc0ff0ffcf0c7cf1
noncomputable def c2459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2459tll c2459tlr
noncomputable def c2459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfef0f8f3efcfbcf2ffcbc323f37fcdfcc8c3e
noncomputable def c2459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3ffff8c3f0cfc0ff
noncomputable def c2459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2459trl c2459trr
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2459t⟩
theorem c2459tll_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tll.values = true := by
  decide +kernel
theorem c2459tlr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tlr.values = true := by
  decide +kernel
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2459tll c2459tlr (by decide +kernel) c2459tll_closed c2459tlr_closed
theorem c2459trl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459trl.values = true := by
  decide +kernel
theorem c2459trr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459trr.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2459trl c2459trr (by decide +kernel) c2459trl_closed c2459trr_closed
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 21761996677
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb588d96b4d2d62cb5ad340028d935250001353ca04a9380036152d6201b2d34002da6aabc2a4e0000a04002800048c000000006012728000180000ac9aaaf00000003281
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16acb5a71c05adad69c7000169a9e5c054806c99f016a365a71c05ab2d38aa016b6b4e2a80548000382000acb4d554002dad3555016a364e2a8000326a797
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779766033229) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16b5996b0d96b5a6cb4c6c9806cb4d4c9a80018000), (unpackWindows 5 3 5 0xb50152549c0028000), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779766033229) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 23045196677
noncomputable def c2461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf033cccf0c3c00f303cf0f33f0c3c3cf0ccc0030c0c3c30fcc3ff0
noncomputable def c2461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d3037c0d3fc4cf1f3c7ff103c7c31fcc73fcc3f3cfcfff30f1
noncomputable def c2461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2461tll c2461tlr
noncomputable def c2461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bff2303bcf2c3c8cf23fcbf32f0c8f32ff34ccdf334fcd30c80f2
noncomputable def c2461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33fff3bcce3f3b0cefc380ce333803f
noncomputable def c2461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2461trl c2461trr
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2461t⟩
theorem c2461tll_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tll.values = true := by
  decide +kernel
theorem c2461tlr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tlr.values = true := by
  decide +kernel
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2461tll c2461tlr (by decide +kernel) c2461tll_closed c2461tlr_closed
theorem c2461trl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461trl.values = true := by
  decide +kernel
theorem c2461trr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461trr.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2461trl c2461trr (by decide +kernel) c2461trl_closed c2461trr_closed
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
