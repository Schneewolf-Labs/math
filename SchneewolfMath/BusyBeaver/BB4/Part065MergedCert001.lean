import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c1018M : Machine 4 := unpackMachine4 22799917207
noncomputable def c1018tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f10cc40f133c4fc0ff00cc000000c0f300031
noncomputable def c1018tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0e30c8f3233c80cd3334f0dffc430dfc37ccd
noncomputable def c1018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1018tll c1018tlr
noncomputable def c1018trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f3c0cc333ccccfceff38cce3c3bf0ef338033
noncomputable def c1018trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffff3f03ff0ff0cff33fc0fcc3ff0fcf3f
noncomputable def c1018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1018trl c1018trr
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tll_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tll.values = true := by
  decide +kernel
theorem c1018tlr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tlr.values = true := by
  decide +kernel
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1018tll c1018tlr (by decide +kernel) c1018tll_closed c1018tlr_closed
theorem c1018trl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trl.values = true := by
  decide +kernel
theorem c1018trr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trr.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1018trl c1018trr (by decide +kernel) c1018trl_closed c1018trr_closed
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 22799933207
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff033c0ffc0efcf4c32333833df3c43f100c40003303cc033c4f3d
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 22799989207
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c40310cc40f10f00fc00000cc0f303fc0
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8f3203c8cf23cf7f3d3fc7ff10cf4c32
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccfceff3b0330338ccef038f0efc3bcce
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33f0fcf3f300ff33f
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 22799997207
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40310cc4cf10f00fc00000cc0f303fc0
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbffd30c8f32fcf43fdffc433d3cf4ffd
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1021tll c1021tlr
noncomputable def c1021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f30fcf033cccc0f3f338fcef03bf0e333bfce
noncomputable def c1021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0ff33f03ffcff
noncomputable def c1021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1021trl c1021trr
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021trl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trl.values = true := by
  decide +kernel
theorem c1021trr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trr.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1021trl c1021trr (by decide +kernel) c1021trl_closed c1021trr_closed
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 22927893207
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c8fff203f3430320fcc830f10f3c40031000000f00030c403f1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff33cfc00ff033ffc3f3f3fcc3cce3fc3830cef00ccc03f
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 22991893207
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c038ff0e03f3430320fcc830f10f3c40031000000f00030c403f1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff33cfc00ff033ffcff33ffccf0f30f33bc033f0fccc03f
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 21782309447
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320cf343fcd0f3c4ff310c3c403f13c0c4033c000c4303c000000c000f0f0fc31
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcfcff0f338ff0e0c33800ff3f03bfff23c03bff320f0cbfc32fcfc80f0e
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 21782389447
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff43ffd0f3c4ff310c3c403f13c0c4033c000c4303c000000f000f0f00c31
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff3fffc00ff0f3380fce3c3fcf00e3fc3bf3f2fc0c83f32fffc830ce
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 21782397447
noncomputable def c1026tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xb010be30000008501be5adebdd2f9677af7400badebdd2f9403af8c96f1ec95b25be98256c2ef1ec95b0002980b140000000800000950b142efa6095b002e77af74
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xbe50078ec402c79e9bd00bae9760402e7a5d81be59e97606f96ba5d812efa6b6de4bbc79db7996f1e76de4bbc001941000a5314065bc00173900b0098d465be9adb79
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 9651457) c1026tll c1026tlr
noncomputable def c1026trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x95d1e77a98b769adea6bdb007b2780167a604e005ae98138b7479dea62e3000409801400090a963000387af5c00070200ba6ba6f6f969ae9bdbd90001c08014025436
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xbbeba6b9796fae9ae5cbbe7a6b972ef0079d9e5bc01e76796f9e9ae5c002ba532f2ef0079d7c000024d17bdb9e982baf6eba60ae0009e94cbe5bc01e75f
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 160903650982) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204354480573) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0xa6bae99e91e7009007000), (unpackWindows 5 2 6 0x96f2efbe500b000), c1026t⟩
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tll.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tlr.values = true := by
  decide +kernel
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 9651457) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trl.values = true := by
  decide +kernel
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 160903650982) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204354480573) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 21852645247
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83f100c8c3200c4331000000c0c300f1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce030c0ff0c38f0e3fc800e3038cce
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 21916653207
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83f1003430d0f0003100003000300331
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f380c303fc30e3cc8cf23fc8cce
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 21916733207
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c33cc803230c830e00f40310fc4f000000c00330033d
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 22492645247
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1330c4c33133cc4003100000300c0f030c031
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f320f0cb3c32ccccb30320ffc400320c0c80c32
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1030tll c1030tlr
noncomputable def c1030trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ce0cc383f0e0c3380c0ecf3cb33f2cffc8030e
noncomputable def c1030trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcccff30ffc00f33f338f3ce3ff3800ff
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trl.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trr.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 22556733207
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380f33cc803230c830e30f40310fc7f000003c00f300f3d
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 21798269227
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff10f373f1f0c43f13fc4031c0c4c0c0003000f030c31
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f80ffc3fc0fec3f8c323f37fcdf0c8cfe
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 21798277227
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f13fc7ff100c4c310003000f033c31
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fccfeff34c32f0cbcfe
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 21798317227
noncomputable def c1034tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc03ff00ff00f0f00f3c0f3000fc0000003c0003c003cf00
noncomputable def c1034tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03400f1033c403f13c0c4fc313f030ff0c000c4ff31
noncomputable def c1034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1034tll c1034tlr
noncomputable def c1034trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff20c0fbfc32ffccbf3f20c0cbf0320fc3433cd0ff343c32
noncomputable def c1034trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc00ff3c3fcfcff000fc0c3f0fcf830fe0f3f80f3f
noncomputable def c1034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1034trl c1034trr
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1034t⟩
theorem c1034tll_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tll.values = true := by
  decide +kernel
theorem c1034tlr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tlr.values = true := by
  decide +kernel
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1034tll c1034tlr (by decide +kernel) c1034tll_closed c1034tlr_closed
theorem c1034trl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034trl.values = true := by
  decide +kernel
theorem c1034trr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034trr.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1034trl c1034trr (by decide +kernel) c1034trl_closed c1034trr_closed
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 21798357227
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc32fff4c3233f83fdf0c43f100c4000c003c0c30c4ffd
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 21798389227
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc703f1000c700313c0c4c0cc0cf33000c00003c0003c03333cc
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcf0ffc3ff8cffe003fc30fecc3f830320cff733fdfc0c80ffe
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 21798397227
noncomputable def c1037tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19261d7192c2d5875c64b0b56000792c626a0001c71926000792c4d58001e4b24c9000071cab240001c70b5700001000000000040192700001004d5c000040005a800071c
noncomputable def c1037tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5aae2b644626ab8ad9124c92e2b644926a03ad912a9a80eb644ab24b8ad912ac900eb644016a03ad911356457192c649915c64b0b56457192c932403ad91189a80eb644
noncomputable def c1037tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328786381100) c1037tlll c1037tllr
noncomputable def c1037tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ac900024b9016a00092e6a9aae2b4b1626ab8ad2c649aae2b4b1932400092e64c92e2b4b1ab24b8ad2c400000eb281aa6ab8ad91000000022810000b8aca0405aae2b4b1
noncomputable def c1037tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab1203ae35592480eb8d54d58b8ad32400280eb8d5931203ae35535600eb4c96498b8ad32592600eb4c9926a00092e6a9a80024b92d5803ad324b562e2b4c9
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690740729017) c1037tlrl c1037tlrr
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2515422852676) c1037tll c1037tlr
noncomputable def c1037trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28007aae9312001eab8b54800038a000a0000e29924800038a4d520000e29924ae2b8d52d52b8ae3564c4ae2b8d54d5203ae354002ae2b8d5ab12b8ae355354ae2b8d5
noncomputable def c1037trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d5315c6ab9354c571aae931315c6abaac4c571aae649315c6ab8b549d71aae4d5275c6abaac49d71aae000a75c6aba4c49d71aae649275c6ab8002c571aae
noncomputable def c1037trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2938965621422) c1037trll c1037trlr
noncomputable def c1037trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24c91d715a7ab2475c569cb561d715a7aa6a001d69d9261d715a74d5875c569c05a80075a7626a001d69e4c900075a7000075c565c0004571597ab24001d69e49a80075a7
noncomputable def c1037trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x926b15c569ea9ac5715a7ab2515c569c05ac5715a7626b15c569cb5645715a74d5915c569ea9a9d715a7626a75c569e49a9d715a7649915c569e4c945715a7
noncomputable def c1037trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24324281767) c1037trrl c1037trrr
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30103) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778598004949) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b89d715c5603ac0038000), (unpackWindows 16 3 5 0xaa6b24d589a80b5ab25264935616ac64989aa4b54b249ab1326240028000), c1037t⟩
theorem c1037tlll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlll.values = true := by
  decide +kernel
theorem c1037tllr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tllr.values = true := by
  decide +kernel
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328786381100) c1037tlll c1037tllr (by decide +kernel) c1037tlll_closed c1037tllr_closed
theorem c1037tlrl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlrl.values = true := by
  decide +kernel
theorem c1037tlrr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlrr.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690740729017) c1037tlrl c1037tlrr (by decide +kernel) c1037tlrl_closed c1037tlrr_closed
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2515422852676) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trll.values = true := by
  decide +kernel
theorem c1037trlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trlr.values = true := by
  decide +kernel
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2938965621422) c1037trll c1037trlr (by decide +kernel) c1037trll_closed c1037trlr_closed
theorem c1037trrl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trrl.values = true := by
  decide +kernel
theorem c1037trrr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trrr.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24324281767) c1037trrl c1037trrr (by decide +kernel) c1037trrl_closed c1037trrr_closed
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30103) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778598004949) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 21798245247
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fccfeffc4c32f3f83f1cfc40310003c0cc0c4ff1
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 21862245267
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f030031000000cc033031
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccc3f30c0fff3f80c3c0c8c3233fb0c3
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 22182245267
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf20fcc8c0f2f00c80c3100fc430323fc300f0c0fc30f00c000000f000cc300031
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff0ff0c33c303f0cffc30f3fbcff20c3f80ff230fcbc3f233fc8f0c3
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 22502245267
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe33cfcf30fc70320003c0c00c4c32
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 22822245267
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7fcc00c70310f333cc0000c0cf030fcc
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffcfe33cfcf303fb0feffc703230c8cfe
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 21862245287
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff3f8c3233fb0033fc43f1cfc40310003c0cc0c7ff1
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 21926245287
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff3f8c3233fb0033fc43f1cfc40310003c0cc0c7ff1
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 22054245287
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0fff3f8c3233f80033fc43f1cfc40310003c0cc0c7ff1
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 22630245287
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff3f8c3233fb0333fc43f1cfc40310003c0cc0c7ff1
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 22694245287
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303ff03333fbcfe30cfff1cfc4ff1c0c4000f0300310fc4c32
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 21798245327
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fc4c3233fbc0c000000c3030031
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 21798317347
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff30c8c3e33f80f10fc7c0c0003c0000c4c0d
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 21798397347
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3233f83f10003c0c00c4c3d
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 21798317367
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff30c8c3e33f80f10fc7c0c0003c0000c4c0d
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 21798397367
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3230f8cfe00c43f10003c00f030c3d
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 21798293387
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff30c8f3233f80310fc7c0c0000300fc300cd
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 21798357387
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfe30fc3f10003c0c00c40fd
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 21798373387
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc43f1fc33ccc00003c0f033fcc
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f03fccfe3cc8cf23fc8ffe
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 21798389427
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fc0fef0f4c3233f80310fc4c3c0003c00f0f0c3d
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 21798269447
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdcfc4ff1ffc7031f0c7c3c0000c3c00c43f1
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ff03fb0feff34c32f0c8cfe
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 21798277447
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3fc7ff10f37c310003c3c00c43f1
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffcfe30cbc3233f80ff
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 21798357447
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33f8c32f0c80ff3ff43f10ff40310003c3cf0c7ffd
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 21798389447
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cff7f0fd0cff7f03dfc0c403f13c3f7f3fc0cff0f3fc3c3f000003c0f3f03cfc3f00031
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ff003fcf0ff3fff80ffe0fffbfffe3cffbf0fe0cff830fe0c0cbf0323c3fbf3fe
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 21798269467
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf373f13fc7ff100c70310000c3cf0f03f1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ff03fb0feff34c32f0c8cfe
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 21798277467
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ff10f343f10003c3c00c4ff1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffcfe30cbc3233f80ff
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 21798317467
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c3ff00f03c3f0f0ff0000000f0003f000f3c0
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff343f0d0cf34300d003c40cf100fc43c0d
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3efffc8303e0f0fbff32fc0c83c32ff0cbf3f2
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3f3fc0f3f0f3f8003f030fc00ff
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 21798357467
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfe30cbc3203fc3fd3ff40310003c3c0fc7ffd
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 21798389467
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff4003100fc433fd0cff0f3fc00000f03cfc0f3f3fc
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcfffeffff800fffc3f80ffefc0c830fe3c3f83ffe
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 21798397467
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12d281016ab9adf32afaae6b7cc00000008a0405a80eb7cc00000000402afa800089c016a0002292afa80eb7cc
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d620000e09f57ae6b9d52d620000e08002ae6b9d5000a03ae754b5780eb9d57d5e03ae754b57ae6b9d5
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48681601) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cd73ab67d5f35ceab80028009ab6000a75cead9f579d73aae2d5e001eab9f578007aae2d5e75ceab8b57cd73aae
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xabea001d71eafacd735bf016a001d71eafa9d735bf000075cda5c0004d73697016a75cd6fc05acd735bf
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38551) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135cceb9ae6b01d600240038000), (unpackWindows 6 3 5 0x2afa80b57d5e5abc0028000), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48681601) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38551) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 21926245487
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff3f8c3233fbc033fc43f1cfc40310003c3cc0c7ff1
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 22054245487
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc0303fc00333fbcfec00fff1cfc4ff1c0c4000f0f00310fc4c32
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 22182245487
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef00c0310000c3cf0f03f1
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 22694245487
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfef0cc3f10003c3c00c4c32
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 22950245487
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33fbcfef0cc3f10003c3c00c4c32
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 21798245527
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcff20fc4c3233c8cfe
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 21798317547
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403103c43f1f303c3c0003c00fc03f3c
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f803f0cfcc3e3334c323cc8f3e
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 21798357547
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f10003c3c00c4cfd
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 21798397547
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe3ff4c323ff80310fc7cfc0003c3cfff0cfd
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 21798245567
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8cfe00c4000f0f03f1
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 21798269587
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc3203f8cfe00c43f10000c3cf0f03cd
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 21798277587
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c8cfe03fc3f10003c3c00c43cd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 21798293587
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fccfe30c8f323ff83f1fff0031fcf00000c03c3cf3f03cd
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 21798357587
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c8cfe03fc3f10003c3c00c43fd
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 21798373587
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c43310fc7cfc00003c0f0f3ffc
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe33c8ff233f80ff
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 21801453267
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f0373f1f0c43f13fc4031c0c40cc0003000c330c31
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f80ffc3ffc3200fbfcdcf34fcd30c8cfe
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 21801453287
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f130c4031c0c40cc0003000c333c31
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03ffcfe00ff0ff30f8c32f0c8fcd0f373cdff34cfe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 21801453367
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33333cfc030333ccc000003c000f0303c3c0
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3403f13c034f33133f3000313c0c4ff31
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c83f32fc3cbf0320cf343fcd0c0c83332
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0cff3cffc00fffffc830fe0f3f8f0ff
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 21865477207
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff3f8c3233fb003ffc73f13fc703100000310fc7c0d
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 22505477207
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdcfc4ff1ffc70310000c0000c43f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303ffcfef034c3233f8033
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 21801493367
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd0fc7c0dfc3403130c4c0c00003003c30f31
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe03ffcf2ffc8f3230cbc32fcc803e
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 21801493587
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3233f83f10000c3c00c7c0d
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 21801509207
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf3430320cf34f00dfc034f3cd3cfc403f10cfc4f031000000031fc0c7f3f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff0fe0c3f8f0fe003fc3f3e3fcfbf03e0c0f8f03e03cfbff3e
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 22185517207
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff3cc8cfe0c0ff0d03343f10000031f034c32
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 22825517207
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37f0d0337ccd0cc43f100000c000c7c0d
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfc0ff33f8ffe3cc8cf23fc8333
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21801533207
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f4c3233f83f10003c0000c4c3d
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 21865557207
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f1f0f4c31000300000c7c31
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfefff4c32f0cbc03
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 22505557207
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3233fbc330fc4c3d0003c0000c7c3d
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21801573367
noncomputable def c1095tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf58015b4c06de78e58b1fb79e3962cdede78e58b1ef79e3962c000000004000079e3962c03de78e58b36f79e3962c
noncomputable def c1095tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eb98000a9d7ae60000a040000002281000004c4a077b580fdb4cdbd60056d301b580fdb4c7ed603f6d300028015b7c
noncomputable def c1095tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127485295436) c1095tlll c1095tllr
noncomputable def c1095tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf580f1ccd7ef678e56c77bd9e395b1dae6001fb176fd9e395b1003678e56c40fd9e395b17bf678e56c41bd9e395b1
noncomputable def c1095tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1732800038206de03f5765fb780fd5d9dede03f5765ef780155d9dbd603c733400780155d903de00557676f780155d9
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127486196941) c1095tlrl c1095tlrr
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25635588773) c1095tll c1095tlr
noncomputable def c1095trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd9fb67ae06de0ad9eb9fb782b67aedede0ad9eb9ef782b67ae00000ad9e5800782b67ae03de0ad9ebb6f782b67ae
noncomputable def c1095trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef7c72cdbe00011cb36f8007c72cdbe03df1cb36f9fbd9fb67ae7bf67ed9ebb6fd9fb67ae06f67ed9ebb7bd9fb67ae
noncomputable def c1095trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68081641390) c1095trll c1095trlr
noncomputable def c1095trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fbdc72cdbe7bf71cb36fb6fdc72cdbe06f71cb36f800dc72cdbe06df1cb36f9fb7c72cdbededf1cb36f80fdc72cdbe
noncomputable def c1095trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9897ded603c679b6f580079f67ae6001e25c1b580f19e6000a0027f180f580009d67bd60002759fb580f19e6
noncomputable def c1095trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830514372030) c1095trrl c1095trrr
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3777364151742) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3f4f1c801501e200240038000), (unpackWindows 23 3 5 0x1bdedfbd837bdbf6f7ec0fd801b7ae7bdbdfb7836fdbdef7bc0f7800fded6fdac1b5edeb7bd607ac0028000), c1095t⟩
theorem c1095tlll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlll.values = true := by
  decide +kernel
theorem c1095tllr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tllr.values = true := by
  decide +kernel
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127485295436) c1095tlll c1095tllr (by decide +kernel) c1095tlll_closed c1095tllr_closed
theorem c1095tlrl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlrl.values = true := by
  decide +kernel
theorem c1095tlrr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlrr.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127486196941) c1095tlrl c1095tlrr (by decide +kernel) c1095tlrl_closed c1095tlrr_closed
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25635588773) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trll.values = true := by
  decide +kernel
theorem c1095trlr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trlr.values = true := by
  decide +kernel
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68081641390) c1095trll c1095trlr (by decide +kernel) c1095trll_closed c1095trlr_closed
theorem c1095trrl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trrl.values = true := by
  decide +kernel
theorem c1095trrr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trrr.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830514372030) c1095trrl c1095trrr (by decide +kernel) c1095trrl_closed c1095trrr_closed
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3777364151742) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 21801573587
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfefff4c323ff83f1f0f4ffc0000cfc00c7cfd
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 21801589207
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8cfe0fc400000c7c3d
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 22185597207
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff7f3df3f43f1000030000c7c3d
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcffe30c8f3233f83c3
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 22825597207
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f7cfd0ff433100003c000c43f1
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffe33c8ff233f83f3
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 21804653267
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf373f13fc7ff100c703100000ccc3303f1
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ff00fbc3eff34c32f0c8cfe
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 21804653287
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ff10fc73f1ffc703103c70cc00000cc00c70f1
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff00fc0ffc3ffc3e33fbc32ff34c3230fbcfe
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 21804653367
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33320fcc830320cf343fcdfc0c8cfcc000c4cccc00000c0cc30f3003f1
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf0ff0f3f800ff033fcf33e3fcfbfff2ff3cbf3f23c0f830fe
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 21804653567
noncomputable def c1103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x177b4a062b880f592d00000008a057193eefbd4cc64fbbef50000012d281cc647bbef500591eefbd45c647bbef517190007bd4000000004000590007bd4cc64001ef500593eefbd4
noncomputable def c1103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xafbbf2d971580f78be000a00272db315800089e017200022980029eefcb6000a000122a2b880003822e620000e0800280f59658ae377d64b4b98ddf592d000b77d6595715800089e
noncomputable def c1103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796851657005) c1103tll c1103tlr
noncomputable def c1103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ae27bbd778b989eef5de8ae2001d77a2b8ddf77ca2e6377ddf28b9880075de2e6203ddf2800280f77ca8ae203ddf2b315ddf78be017203de2f9715ddf78be017377de2f8002ddf77ca
noncomputable def c1103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3315beefac70172fbbeb1c05c9eefac75c567bbeb1f3159eefac75c56fbbeb1d7158007ac7cc56001eb1c0001eef6972e62fbbd77800000096970000fbbda5c05c8007ac7
noncomputable def c1103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386054542814) c1103trl c1103trr
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510465689790) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x177dc07bbeef3dde00240038000), (unpackWindows 7 3 5 0x2e4b98c571cc56b8ac0028000), c1103t⟩
theorem c1103tll_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tll.values = true := by
  decide +kernel
theorem c1103tlr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tlr.values = true := by
  decide +kernel
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796851657005) c1103tll c1103tlr (by decide +kernel) c1103tll_closed c1103tlr_closed
theorem c1103trl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103trl.values = true := by
  decide +kernel
theorem c1103trr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103trr.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386054542814) c1103trl c1103trr (by decide +kernel) c1103trl_closed c1103trr_closed
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510465689790) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 21804709207
noncomputable def c1104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e620000e0a3988000382000b77de594b98ddf79658e6377de59400280f79652e6203de594000012d281000000004000000002281000177dca0639880f7965
noncomputable def c1104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c9ef2ac6cc727bcab1b31c80f78be017377de2fb31cddf78be017200022980028009cb600007bc96580003ef2596cc72000227805c80f78be
noncomputable def c1104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c1104tll c1104tlr
noncomputable def c1104trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e627bbf37a3989eefcde2e62001f37a3988007cde000a7bbf378005ddf77ca2e6b77ddf28b9a80f77cacc72fbcab1800580f77ca8e6a03ddf2a39addf77ca
noncomputable def c1104trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cbeefbd7cc72fbbef5f31c8007bc701727bbef5f31c9eefbd700007bbeebc0003eefbaf2e62fbbf37a398beefcde00000025a5c05c8007bc7
noncomputable def c1104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737082590) c1104trl c1104trr
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24896285382) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x177dc07bbeef3dde00240038000), (unpackWindows 6 3 5 0x331c80b98e625cc40028000), c1104t⟩
theorem c1104tll_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tll.values = true := by
  decide +kernel
theorem c1104tlr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tlr.values = true := by
  decide +kernel
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c1104tll c1104tlr (by decide +kernel) c1104tll_closed c1104tlr_closed
theorem c1104trl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trl.values = true := by
  decide +kernel
theorem c1104trr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trr.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737082590) c1104trl c1104trr (by decide +kernel) c1104trl_closed c1104trr_closed
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24896285382) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 22188717207
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3cbc32ff34c323cc83cd3337ccd0fc400000c40f10334fcd
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3cfff3f33fc3033ffbffe33fbc3e3cfbf3ef3f833f
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 22828717207
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0fc40cd333433100000c000c40f1
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc323f37fcd30c8f32
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1106tll c1106tlr
noncomputable def c1106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c1106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1106trl c1106trr
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106trl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trl.values = true := by
  decide +kernel
theorem c1106trr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trr.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1106trl c1106trr (by decide +kernel) c1106trl_closed c1106trr_closed
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 21804733267
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff73f13fc7ff100c70310000cccf3303f1
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ffc0fbc3efff4c32f0c8cfe
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 21804733287
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3c43f10ff40310000cccf330cf1
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfe30cbc32f0fb03f
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 21804789207
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e0c3f83032fc0c8f03e0cff4f3fd00000003100fc7f3fd
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcfffeffff800fffcff80ffefc3f833fe3cff83ffe
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 21804797207
noncomputable def c1110tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb56ce338d52d5a03ce355b5680f38d5000b38ce3540004e2b281000000004000000002281000004aca0400280f38d5
noncomputable def c1110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb19c6ab80028009aae000a79c6abaada800079e2d5e0000e09b578000382000a000122805a80007a6
noncomputable def c1110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878727538901) c1110tll c1110tlr
noncomputable def c1110trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b56c671ace2d5a79c6b39b569e71ace2d5b19c6b38b568007aceab6a03cdb1805ace336c6ab6b38cdb19b568007ace
noncomputable def c1110trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab6a001e6feadac6719b7016a001e6feada9e719b7000079c565c0004671597016a79c66dc05ac6719b7
noncomputable def c1110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38295) c1110trl c1110trr
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294405830) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cc079c6713ce200240038000), (unpackWindows 6 3 5 0x2ada80b56d5a5ab40028000), c1110t⟩
theorem c1110tll_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tll.values = true := by
  decide +kernel
theorem c1110tlr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tlr.values = true := by
  decide +kernel
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878727538901) c1110tll c1110tlr (by decide +kernel) c1110tll_closed c1110tlr_closed
theorem c1110trl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110trl.values = true := by
  decide +kernel
theorem c1110trr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110trr.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38295) c1110trl c1110trr (by decide +kernel) c1110trl_closed c1110trr_closed
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294405830) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 21807853227
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3f03fccfef334c32f3fbff1cfc4ff1c0c4000c0300310fc4ccd
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 21807853247
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3f03fccfef334c32f3fbff1cfc4ff1c0c4000c0300310fc4ccd
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 21807853327
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03fcccd30c8cfe00c43f10000c00c03000d
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c1114M : Machine 4 := unpackMachine4 21807853347
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0fc43313cc4ccd00c43cccf300cc000300cc330c31
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3ffbff233fbcf2f0c8cf23fcbc3f
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 21807853367
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f1000300c00c4ccd
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 21807853427
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40310000c00c0f3031
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fbc3f03fcc32c034ccdf334cfe
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 21807853447
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc7c310fc4ff1c0c70fc00c703c000300003f0c31
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03ffcfef0ff0fff0cbfcd30cb3cdf3343cd3f34cfe
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 21807853467
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3f03fccfef334c32f3fbff1cfc4ff1c0c4000c0f00310fc4ccd
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 21807853527
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc430dcff00310cc4fc0c0f0cc000000c00f030fc
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffffffc3f03ffcff3fc8cfe3f34c3233c8ffe
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 21807853567
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320fc4ccd3f373fc000303cc3f0031
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f3fc8cfe3ff80ff
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 21807861207
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3f03fccfef334c32f3fb00d3fc7ff10fc400000c7031cfc4ccd
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 21871869207
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf37ccd0f370cdffc40cd33373f1f0c43f1c0c4000c00003130c4ff1
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ffc3f300cc3f03fccfe03fb0fe00fbfcd30cbc32c0fbcfe
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 21871877207
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f37ff10fc4ff13337c3133c4031000300030c7cf1
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0ffc0ffc3fc3fccfef3fbc32ff34c32f0fbc03
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 22511877207
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034c0dffc73f13fc400df3c703133c7c000000c0000c43f1
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03fc0cfc33f0fccfef3f8c323337ccdf0f8033
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 21807893227
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0cc43f1333430c00000c00f00031
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcffe33c8ff233fbc3f
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 21807893327
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f03fcf3233fbc3f0fc4ccd000030c00c4c32
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 21807893347
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f03fcf3233fbc3f0fc4ccd000030c00c4c32
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 21807893427
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f03fccfe30c8f32f0fc3f10c3433c0000cc000c4ccd
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 21807893467
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f33f8ffe03fccf23f34c320fc40000cf00313334ff2
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 21807893527
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8ccd3f34c3200c433100000c00cf03f1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0fffc3f3fc8cfe3ffbf3f
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 21807901207
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f03fcf3233fbc3f0c34ccd00000310fc4c32
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 21807933227
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4c31f0c73f100c4cccf33300c0003000f033031
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03ffcfef0ff0fff0cbffd30cb3fdf3f43fd3ff4cfe
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 21807933247
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3f03fccfef3f4c32f3fbff1cfc4ff1c0c4000f0300310fc4cfd
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 21807933327
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03fccfd30c8cfef030031000000c30303f1
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 21807933347
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03fccfd30c8cfe00c43f10003c00f030c3d
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 21807933427
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f03fcc3233f7cfd33f83f130f7c3c0003c0000c7c3d
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 21807933447
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c310fc4c3d33f3cfc0003c00f0f0031
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccff30cbc320ff4ffdfff4cfe
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 21807933527
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffffffc3f03ffcff3fc8cfe3ff4c3233c8ffe
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 21807933547
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f10003c3c00c4cfd
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 21807933567
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f10003c3c00c4cfd
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 21807933587
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40310fc4cfdf3f0ffc0003c3c33f3ffc
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30c8cfe3ff8cff
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 21807941207
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f43f10000031f0c7c3d
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfefff4c32f0cbc3f
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 21871949207
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd30c7c31000300000c43f1
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccff33fbcfe30cbc32f0fbc03
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 22511949207
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd0fc4c3d0003c0000c7c3d
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccff33fbcfe30cbc32f0fbc33
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 21807957207
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfef0fccfd00000310fc4c32
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 21807973227
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03fccfd30c8cfe0f30031000000c03303f1
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 21807973247
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd00c433100003c00f303f1
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcffe33c8ff233fbc3f
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 21807973267
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf233f43fd3ff43310fc43cc00003c000c40fd
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3fe03f8cfe3ff80ff
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 21807973287
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f100003cc00c4cfd
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 21807973327
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc0fff3ffc3f33f8ffefcfcc3233f4ffd00c40000c003cc0fc4f32
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 21807973347
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfd3ff433100003cc00c43f1
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f3fc8cfe3ff80ff
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 21807973427
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fccfd0fc4c3df0f7cfd
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 21807973447
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f100003fc00c4cfd
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 21807973467
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f100003fc00c4cfd
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 21807973487
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd0ff4ffd00c433100003c00ff03f1
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3fc8cfe3ff8cff
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 21807973527
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320fc4cfd3ff403100003c00ff0331
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f3fc8cfe3ff80ff
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 21807973547
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33f8ffe03fccfd3ff403100003fc0fc4c32
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 21807981207
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33f8ffe03fc3fd3ff43f1000003133f4c32
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 22191989207
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ffd30c8f320fc4cfd000030000c43fd
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fff3f0ff8ffe0f0c0ff
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 22831989207
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc83fd3ff4c320cc43f100003c000c4cfd
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fcfc3f33f83fe3ff80ff
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 21807997207
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fffffc0ff3ffbc3ff3fcffd30c83f1000003133f4cfe
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 21814269247
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc43f103343cc00000c00f00031
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff8ffe03fc0fe33c8ff200f8cfe
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 21814357247
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfe30fc3f100003cc00c40fd
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 22582245387
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff130c80f133c43f10f30fcc00000cc3330031
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fcffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 21814309427
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4ffcf3f03fcfff3c3c03f00c00003c0030f0cfc
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3fff0f8cfe3ff8ff200f8c323037c0d33c8c3e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 21814389427
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfef3f8ffe33c8ff230f7c3d30c80fe
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 21814357447
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfef0fc3f100003fc00c4cfd
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 22524645227
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26c05ef131318af73b3c8c62bdcecf2d8c0000b2c0000000040318b00001000012bdcec70098af73b3c
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8db005d5b86d8c00026d94db005d5b8400000022818c6c05ef13136c000bc6c8db0002f1b00000175281
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312919370828) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26cbdcdf88002800bdd6b61a002f75936c017b9b6000a000162b186800058a000005ee65a36c017b9b6
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c63b9be36c098ee6f8db4c63b9be36ed8c000bab78c6cbdcdf880006e674830000002ea5c004ee6f8db
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312967571426) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49755010) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2f6bdcc0058000), (unpackWindows 11 3 5 0x16c6236c26d88c6c98d809b46314c6204c40048000), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312919370828) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312967571426) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49755010) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 22524645267
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc80310000ccc3f303f1
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303ff3fec3f8cfe0ff8ffe
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 22524645287
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8ff130c83f200c4cf10000ccc3f303f1
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3ffffef3f83fe3ff83f3
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 22524645467
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffff83f30ff8cfef3f8ffe0fc83f130c8ffc0000cfc00c7c3e
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 23107053247
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff0f34c320fc803100340cc000000c0f300cd
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 23107061247
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc3cd30c83f200c400d00000cc0f300cd
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 23107077247
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff000c0f20fc83c30f3400d03343cc00000cc00c4c32
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 23107093247
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff3cc83cd30c83f20c3403100340cc00003000f300cd
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 23107101247
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0fc8c3233c8ff2033433100343cc00000cc00c43cd
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 23107117247
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433100340cc00000c00f003cc
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0c0c3c303fcff230c8cf20fc8003
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 23107133247
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f40fdc0c4fcc00c403d0f330cc3330c0c0000c0003333cc
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcf0cfc3c3ff3f23fc8c320ff73fd0fc83c3
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 23107173247
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc40cc00000c00f003cc
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc3f20ff4c3233c8ff2
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 23107189247
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff30c80f20fc803d03f43cc00000cc00c43fd
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 23107197247
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fc3f20ff4c32030c03100f40cc000000c0f300fd
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 23142245267
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c83032000c80031c00c70032c0f30300c00f33000c00000000c30030c3cc
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00ff33f0c0fc3c3f0c3fc33030c00c3c030c00fec0fc8c3f2c03f830c3
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 23107093427
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc00f0c3c0000c00f003c3c
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f20f0cc0dfff00310037c0d
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 23107101427
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f20f0fc0d00c400d3034c32
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 23107173427
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c0003c0030f00fc
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f20f0fc3dfff003130f4c32
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 23107061447
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3334c0d003700d03373fc00c70fc00000fc0ff3031
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcf0cfc3c3ff3f23fc8c32cf34fcd0fc83c3
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 23107077447
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf23034ccd3f373fc00c70fc00000fc0ff3031
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0f0f3c3cfc8ff2c00cfc3
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 23107101447
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc83c330c8ccd3f34f320c3400d30343fc00000fc00c4f0d
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 23107117447
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f0cfc3f23cc80f20f0cfcd3c34ccd00c400003f03fc3034c32
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 23107173447
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fcffd30c83f200c4c3d00000fc0ff0cfd
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 23107197447
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30c83f20f0cc3d33f43fc00000fc00c4ffd
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 23126245487
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3f0f383c33cfc3f230c8f320ff00000c000fc00c40ce
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 23129445487
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c3233c803100000fc0ff0331
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f03383ce0f0c0ff
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 23158245487
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c83fc00003c003f0031
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f03f83fe0f0c0ff
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 23171053247
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff0f34c320fc803100340cc000000c0f300cd
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 23171053287
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff000c0f20fc83c30f3403103340cc000000c0f30c32
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 23171061207
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f20f0c0cd000003100343cd
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 23171077207
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f20f0c03f0f34c32000003103340f2
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 23171133227
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cc30f3330cc3033030cc00f30c00c00330000c000030000c003300cc
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff4c3fdc00c4c03100ff43fcccff330fccccf300fcc33f300031
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc8cff20cfcb33f203fc803f2c0fc83032c3ff4cffdcc0c8c3f2
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfffc03fcc0ff03ffc3fc3cff0f0fc3cffc80fc333f0c00ff
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 23171133247
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd00f703d03f4fcc00c4c0c0000c003333031
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcfc303ff0ff3fc83c330c83f2cfcb3c3
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 23171133287
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf2c3f43fdcff4031c0c4ccc0000c0c3f300fd
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0f0f3c3cfc8ff2c00cfc3
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 23171133447
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc303200fc80fc3000c4f03d00003f0000c3f003fd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 23190357207
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3f0f383c33cfc3f230c8f3203f40000c000310ff40ce
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 23222357207
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20ff4c3233c833100003c000c40fd
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f03f83fe0f0c0ff
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 23241493207
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff0338f320fc83ce0f3430d033403100003000034c32
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 23241573207
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff403d03f403100000c00f00331
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0ce33c83f23fc83ce
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 23270245227
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32c0c4c313f303cccf30031c330c0c033000c0003000c030ccc
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff33fc3ff03ff3c33f0f0ffcffb0fe0ff8ff20fcb3f203f83c3
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 23270245287
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc830f200fc833f20ff3000310000030cc0cf303032
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff300fc00ff00ff80ffe03f0cc0ff
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 23270245327
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0ff83c30fc8c323cc80fe3f30f0c3330c0c000000c0c30031
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 23270245387
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f0cfc3fe0fc80fe0f0cf3200c4c3233300003030f0c3f300f2
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 23270245527
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff0ffc00c40fc00003c030f0cfc
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe33c83f23fc83fe
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 23270245567
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc3f203f83fe3ff00310000c3c33f0c32
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 23270245587
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03f83fe0f0c03130c8cfc0000c3c3ff03f2
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 23747045227
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2fcf300031c00c433ccccf30c0cc00003000cf0330f3cc
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcffccfff3fffcccff3f3fcc0ff330fcbc3f2c3fcc3ff3
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 23747053247
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2c00c4c0cdf0334f3ccfcf3033cc00003000cccf300031
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcffccfff3fffcccff3f3fcc0ff330fcbc3f2c3fcc3ff3
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 23747061247
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2c0034c0cdf0337f3cc000c733cc0000033cc3cf330031
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcffccfff3fffcccff3f3fcc0ff330fcbc3f2c3fcc3ff3
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 23747077247
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31ccf30f3ccfcf33f0cc0000030003c33033cc
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c0c8c0f2f03c8c0cd00037000df0037c0cd
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3ccfccf3f3fcfcf003330fcbc3f2000cc33f3
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fffffcf003f003ff3ff333fcfcff30ffccfff3
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 23747093247
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20fccc32c3373cd3ccb00d00c400d33300003000f003f3330d
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 23747109247
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcf32cf34c320fcb00dcc34fcc0000ccc00c70cd
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 23747117247
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0dcc34fcc00c700df303fc00003c00fc00ccc
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcc333ccc3f33cc80f2c3373cd30c83f2
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 23747133247
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd30ff4c031cff300031300f433ccccf33300c000033000cc3303fcc
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc00ffcffc80ff3303ff33f203fc803f20c0cb30320cfc83ff2
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 23747173247
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f00ccc00000c03300fcc
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff20fcc0ff3cc8cf2c3f73fd30c83f2
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 23747189247
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8cf20fc83f3cff703dc3f4fcc0000ccc00c4c32
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 23769445267
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f3130cbc3200c4c310000ccc3f30331
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccffc3383ce3fcbff2c03b3ce
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 23782245267
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c80031300cbf00c00003300c3c03033cc
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f303fcf30f300fc8c0fe0c3ccf0f3
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 23791845267
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303f80ff3cc0fc30320000033cc000c403f2
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 23747045287
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc3f3c0ff0ff0fc8c3233c8fcc0000ccc00c4ff2
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 23747093427
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf0f0cfcf3f003c0000c00f000c3c
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f20fcfc0d00c400d3034c32
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 23747101427
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc83f3f03400d3034c32fff3cfc3ff3c3c0003c0033f0031
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 23747173427
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20fcfc3d00c4c3d30c8ffc33f3cfcf0f0000f000c3c03f3ffc
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 23747061447
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cbc00d3c337f0cdfcff000310000033fcccff30031
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff3ffcffff3003ff0ff3c0fcbc3f203fcfcff3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 23747101447
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20fccc32f337fcd3cc8f0d3037c0d00c400033f0ffc0037f0d
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 23747173447
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303ffffd30c83f200c7c3d0000cfc3ff3cfd
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 23759845467
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c338f3ce3cfc80ff23ffc830323c3c83ffc0000033fc000c403f2
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfff0ffffc3ff0cffc0fff003ffc0ff3ff380ff3f00fc03ff
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 23766245467
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc803130cbc323cf0cfc000030030f0ffc
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffffce0fcc0fffc3bcce0fcbff2f0383ce
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 23791845467
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c3f80ff3fc0fc30320000033fc000c403f2
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 23798245467
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303ffc3ef3fbffe00c4c320000cfc3ff03f2
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 23759845487
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce33c83f23fc80310000cfc3ff0c32
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0ff0fcf03ff0ff0ff
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 23775845487
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8f3203c80310000cfc3ff0c32
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc0fff3fc33f3f383f3f0fff3f
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 23788645487
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c83f2f0f80310000cfc3ff0c32
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fccfff3fc3f30ff8ffefffbc3f
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 23791845487
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3ff83f303fcc320fc8ffc0000cfc00c4cfe
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 23798245487
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833130c8cf20ff0ffc00003c033f0031
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0ff8ffe0fcccff
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 23804645487
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcffe0fcc0ff33f8c320fc8ffc0000cfc00c43fe
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 23807845487
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fc3f3f0ffcff33f8c320fc8ffc0000cfc00c4ffe
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 23747061547
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3cd30c83f200c400d0000cfc3ff00cd
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 23811053227
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2ccf34f3cdfcf340031c00c4c0cc00003000cf033033cd
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcffccfff3fffcccff3f3fcc0ff330fcbc3f2c3fcc3ff3
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 23811053247
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2ccf34f3cdfcf370031c0037c0cc00000c0cc000c433cd
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcffccfff3fffcccff3f3fcc0ff330fcbc3f2c3fcc3ff3
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 23811053327
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3330cc330f000000c000c0300c
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f20fccc320034ccd3f34f32
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 23811053367
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcf323f34c320fcb3cc00c730c000300cc330ccd
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 23811053527
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc70fccff00310f00fc000000c0330303c
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc83f303fccf23334fcd30c83f2
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 23811053567
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8cf20fc83f33f3403133370fc000303ccff0c32
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 23811061207
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2ccf34f3cdfcf34c0cdf03370031000000031c003433cd
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcffccfff3fffcccff3f3fcc0ff330fcbc3f2c3fcc3ff3
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 23830269207
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340310034f000000c00f003f00
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbfcd00cbccd3c37f0d3334fcd
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b3f2c03b0f20ccb3323cc83f2
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcff3ffcfcf3cf380f333cc3f3
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 23862269207
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcff83f3c0f80f20fcb0fe3f3430d3334fc00000cc000c4c32
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 23811077207
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc3f3c0ff0ff0fc8c3233c8ccd00000313f34ff2
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 23811133247
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc303200fc80ff3000c7c03d0000330003c33033fd
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 23811133327
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20fccc3233f4ffd3ccbfccfc33cccf0300000030c0c3c30031
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 23811133447
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3003fc33fd0c0c803f2000c4f03d00003f0003c3f3f03d
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 23811133527
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc83f303fccf233f4ffd30c83f2
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 23811173427
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f20fcccfd00c4c3df0f4ffd
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 23881493207
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfce0fcc3f230c8f32333b0cdc03730d00c40003000f0000373cd
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23881573207
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3f0003100000c03300331
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce0fcc0ff0fc8ff230c8f3233c8cce
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 23894245447
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000030030f033c
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32f0c8ff1fcc4cf1f3c7ff1
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1263tll c1263tlr
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ffff383f333fc3ce333bccef03bcf20fcbff2fc38fce
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 23894245487
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000030030f033c
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bff2f03bcf2f0c8f32fcc83f2
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1264tll c1264tlr
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3fcfff333ffcf3fccccf3ff3bcce0f38fcef0cc3f3
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 23910245227
noncomputable def c1265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c000300000300cc
noncomputable def c1265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c4c32f0cb0313f33fcc00c4c31
noncomputable def c1265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1265tll c1265tlr
noncomputable def c1265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccffefff83f3f3f83fe3fcbff233fb3fe
noncomputable def c1265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcc0ffc3ffcff
noncomputable def c1265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1265trl c1265trr
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tll_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tll.values = true := by
  decide +kernel
theorem c1265tlr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tlr.values = true := by
  decide +kernel
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1265tll c1265tlr (by decide +kernel) c1265tll_closed c1265tlr_closed
theorem c1265trl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265trl.values = true := by
  decide +kernel
theorem c1265trr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265trr.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1265trl c1265trr (by decide +kernel) c1265trl_closed c1265trr_closed
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 23910245287
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f8ff2ffc83f233cbcf2cfcb031ff30031f330000f030ccc3f30c32
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0ffcff30fcf3f3fff83fecff8ffec0cfff3
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 23910245327
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffe0fcc3f230c8f3233fbfccfc33cccf0300000030c0c3c30031
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 23910245387
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbfcc00c4c323c33f0c0000c0cf033ccc
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00fcc3f3cfcffe0fc80fe33f83f3
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 23910245487
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f233f803130cbc32f3f0ffc0003c3c33f3ffc
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff33ffcfff0cc3f30ff8ffefffbc3f
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 23910245527
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff83f303fcff230c8cf20fc8cfe
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 23910245567
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3f233f8ffefff00310003c3cf3f0c32
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 23910245587
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbffc00c7cfc0003c3c33f0ffc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f333f83fe3ff80ff
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 23974245267
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f830fef00c8303200fc833cc000c4f00c00003300cfc030c032
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc33ff03fccf03ffc0ff30f33c3cc0ffe3c3fbf0fe0c3cff0f3
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 24134245227
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7bcdf1be1016f37c6f84b7bcdf1be1c5340009b440000002281000133a4a04002cdf1be12e28002f530b7c0173a3cbdf005ce8f005c0173a1c000000004029aa0000100c53400028b2f8a000bd4c
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2df0b9be34ef7c2e6f8d3c534002e6dc0002e674830000002e65c05c2e6f8d32e2805cdfa8b7bae6fc46bdeeb9bf118002ae67c26000a000162a9a6800058a016eb9bf11af8a01737ea
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1520514) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1735cde002d7338000), (unpackWindows 11 3 5 0x18a6af7c16f801717bdcb7b80b7be285c500028000), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1520514) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 24134245267
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d2003b67667480000382a42603b674613980ed9d19ce603b674690b000082c00000008a0673a000081c0000000040213a000081c016805be0700003ce9281
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ce8001db0e90b00076c30000b79d20c000000b79784e8001db0e1398007a369ce6001e8d8002ade7a26000005bce08002800058aa426001e8d8b48000bb3e
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295660020610) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x16f0016b79c0038000), (unpackWindows 10 3 5 0x290b4e7484e802d2739c273a4265a400028000), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295660020610) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 24134245347
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8f3130c43310fc43cccf300cc000300cc330031
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fccce0f38ff2f3c83f2ffc8fce
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 24134245367
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff3338f320fc8fce0fc73cc00c730c000300cc330c32
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 24134245467
noncomputable def c1278tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a06d1b00ed8cca46cd9b6332d1b366d8cc0168d9be27291b00008ac00000000402d1b000089c016805be27291b00ed8cc
noncomputable def c1278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2368cdb3b36000b379e89a3688007b368da276cecd8002800058a8da20000e08000016f3820000d9bce08002ade7a26
noncomputable def c1278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63869569) c1278tll c1278tlr
noncomputable def c1278trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4de74832d22d9b676a368b66d9da0000b79d20cb4880ed9da2d2276cecf8b48cdb3b3e000ad9b674a36880ed9da
noncomputable def c1278trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1b4db36c7b46c76cdb1c05a4db36c7a46d36cdb1c05a1db36c7000136cde5e91b00076c7b46c001db1e91b1db36c7
noncomputable def c1278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46999) c1278trl c1278trr
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775375862590) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136cced9b66f02ded9b4076800b9bceb79c0038000), (unpackWindows 7 3 5 0x168da91b00b48da25a440028000), c1278t⟩
theorem c1278tll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tll.values = true := by
  decide +kernel
theorem c1278tlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlr.values = true := by
  decide +kernel
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63869569) c1278tll c1278tlr (by decide +kernel) c1278tll_closed c1278tlr_closed
theorem c1278trl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trl.values = true := by
  decide +kernel
theorem c1278trr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trr.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46999) c1278trl c1278trr (by decide +kernel) c1278trl_closed c1278trr_closed
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775375862590) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 24134245547
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c4c31f0c7cf1cff30fc0ff303c000300003f0031
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3f33f3bfce03fcccef3383f230cbc32f0383ce
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 24134245567
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff33383f23fc8fce30c80310fc70fc000303ccff0cf2
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 24137493207
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3400dc0340310000c003c003f1
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfce0fcc3f2cf34c323cc8cce
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c1282M : Machine 4 := unpackMachine4 24137573207
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333dc3f43f1c0f433d3f0003100000c03300331
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce0fcc0ff0fc8ff230c8f3233c8cce
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 24140645207
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001629d1a000071e8d1c0000e09d670000382000005b4e09d1880f38d18c6203ce34400034e9281000000004000000002281a3a203ce344b4700f38d9
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c68001e6ee8eb00079bb0000b69d20c000000b6977468001e6ee8e88007a4e7462001e93a8eb000072e016805b5c78002ada7a262d1c002ecda3188007a4e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412161009438) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x16d0016b69c0038000), (unpackWindows 10 3 5 0x28eb4634746802d2318ba31a3a25a380028000), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412161009438) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 24143845207
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcfce0fcc0ff3fc8cf20fc83f1000003130c8cce
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 24150245447
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000030030f033c
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbff130c83f1fcc4cf1f3c4ff1
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bf0e333bff2fccbcf20fcbc0e
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ff3f3bfce0fcccff
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 24166245287
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff23cfc80ff200fc830323c3c833f2000c43fcc3ff3033cc00000f0cc3cf300ff1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff33fffcfff0cffcc3fff0ffc0fff303ffc03f003fc3ffe0cff80ffe03fcfc0ff
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 24166245327
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33f0cf333c0c000000c3030f0c
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffe0fcc3f20fc4c323cc8cfe
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 24166245387
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbfcc00c43f13c33f0c0000c0cf033ccc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03f30fcf3f33f8ffe03c83f203f83f3
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 24166245527
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff83f303fcff230c8cf20fc8cfe
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 24166245567
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff0fc8cfe3ff80310fc7cfc0003c3cfff0c32
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 24166245587
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fff00310fc7cfc0003c3c33f0ffc
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f333f83fe3ff80ff
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 24172645207
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffffe0ff8ffe0fcccfe0fcbc3e30c800000c43f1f0cbcfe
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 24175845207
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0fcfc3f03fc3f233f83f1000003130c8ffe
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 24387053247
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c4000033000d
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 24387061247
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c4000033000d
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 24387069247
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32030c3c300c400d000000c0330032
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 24387077247
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c00d00000cc00c4c32
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 24387093247
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c4000033000d
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 24387101247
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c4000033000d
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 24387109247
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32030c3c300c400d000000c0330032
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 24387117247
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c00d00000cc00c4c32
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 24387133247
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c0310000c00033003d
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 24387141247
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4c31f0c43cc00000cc00c403d
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0c83c33ff7ffd30c80ff
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 24387149247
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c4000033003d
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 24387157247
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30c403d03f43cc00030000330031
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3ff0c8c030f0c0ff
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 24387173247
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fccf20ff4c323fc803d00c4331033000003003c00f300fd
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 24387189247
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0c03d00000cc00c4c32
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 24387197247
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80c30f0c031000000c033003d
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 24393445267
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c300c40000330c32
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 24387061427
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc320f0cfc3c0c70fc00c4c3c0003c0003f0c0d
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 24387141427
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0c83c330f7c3d30c80ff
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 24387053447
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3130373fc00c703103f30fc0003000c0f03fc
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc0ffc3fccff0f0f3c33f34c32f0c8fc3
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 24387061447
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f0f3c33f0f03130370fc00000fc00c4c32
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 24387077447
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c3c00c3c33f0f03130370fc00000fc00c4c32
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 24387101447
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c00d00000fc00c4c0d
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 24387133447
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c0310003c0003f0c3d
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 24387141447
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d33f7cfd00c7c3100000fc0ff0c3d
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc320f0ccff
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 24387157447
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3130f4cfd0ff0031000300003f0c31
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cbc030f0ccff
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 24387173447
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400003f0c3d
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 24387197447
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400003f0c3d
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 24393445467
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f0f3c33f0f03130cb0fc00000fc00c4c0e
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 24451053247
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400000300cd
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 24451053267
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32030c3c300340cd000000c00c4032
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 24451053287
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c0cd000000c00c4c32
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 24451053387
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c0cd000000c00c4c32
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 24451053447
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd30c4031c0c4c0d0ff00fcc3f003c0003000c0f33fc
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0ff3f0c0ff33ffc320f0cfcd0f373cd30cb3c3
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 24451053467
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400000f00cd
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 24451053487
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c3300c3c33f0c0cdc334031000003cc0c4c32
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 24451061207
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c3003400000c40cd
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 24454269207
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c3033400000c4c32
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 24486269207
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fcc3200f80c300340cd0000c0000c4032
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 24451077207
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0c30f0c03f0334c3200000310034003
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 24486317207
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0c03f0c0cc3e000c0c3033400d30340310003c0003c4c32
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 24451133247
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f0f3c33f0c0fdc3f40310000c0cc0c4c32
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 24451133267
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40310000c003033031
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c3c0c8c32330f3c3
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 24451133287
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c3c00c3c33f0c0fdc3f40310000c0cc0c4c32
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 24451133447
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff0031f0c4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc320f0fffdf3f43fd30c80ff
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 24451133487
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0ffc330c80fdc3f40310000c3cc0c7c03
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 24451141207
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd30f7c3d0000031f0c40fd
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc320f0ccff
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 24451157207
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f03f400000c4c32
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 24518245247
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03383c300c40000030c32
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 24521453207
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03383c3003400000c4c32
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 24521493207
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03383c3003400000c4c32
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 24521533207
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce0f0c03d0000c0000c4c32
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 24521573207
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fc0ce33c8ff20f383fd00f40fd00c400003003c00cc4c32
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 24550245227
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c313f303cccf30031c330c0c033000c0003000c030ccc
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0ff3f0c0ff33ff3fe0f0f0fef0c80fe0ffb3c3
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 24550245247
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f0f3c33f0cc3203f80310000c0cc0c70fe
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 24550245327
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c031000000c3030c32
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 24550245527
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fc3ff00fc00003c030f0cfc
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe30c8cf23fc83fe
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 24550245567
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f0c32
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 24550245587
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f0c32
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 24553533207
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3d0003c0000c4c32
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 25027053247
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcf031c037ccc0000ccc00c4c32
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 25027061247
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcf031c037ccc0000ccc00c4c32
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 25027069247
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb031c037ccc0000c0c3330031
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffff303ff3f303cf0f30fccff3
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 25027077247
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f300cc3f33fcf00dc0c400df3300003000ccc00c4c32
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 25027093247
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc034c320fcc0310000c00333000d
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 25027101247
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3cc700dc3340310000ccc3f30c31
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3f0cbcf2ffc80ff
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 25027109247
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83f300c4000333300d
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 25027117247
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00d0c0340031300c4c00d0c03030cc00000f000fc000f0cc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303fc33f3000fc303f3c0cc00f30c0cb30320c0cc03f3
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 25027133247
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfccc320fccff300f4031c0c4ccc0000c00f33303d
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 25027141247
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff4cfdf3f7c3dc0f4c3dc3f4c3100c70313f300003333cccff33c31
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfc32fff4c320fcc0ff
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 25027149247
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcf031c0f7ccc0000ccc00c4c32
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 25027157247
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc0c703d30f7ccc0003c003330031
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffff303ff3f330cfc330fccff3
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 25027173247
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f00ccc00000c03300fcc
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc83f303fcf32c3f73fd30c8cf2
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 25027189247
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff230c8cf20fcf03dc3f4fcc0000ccc00c73fd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 25027197247
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f3f3cc3f33fccc32c0c703df330000f030ccc00c4cf3
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 25033445267
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcf03130cbccc0000ccc00c700e
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 25027061287
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb031003700d3333ccc0000c00f030031
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffcf03f03ff3f333cfcf30fccff3
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 25027109287
noncomputable def c1370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c1370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc32f0c8032c0c400dc037032
noncomputable def c1370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1370tll c1370tlr
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03f3fcfff30fcf0f333cfcf3cfcc0ff
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1370t⟩
theorem c1370tll_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tll.values = true := by
  decide +kernel
theorem c1370tlr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tlr.values = true := by
  decide +kernel
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1370tll c1370tlr (by decide +kernel) c1370tll_closed c1370tlr_closed
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 25027141287
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330cbc3200f703130c703dff33ccc3f33c0c0000c003330031
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03ffff3c0ff3f3f3cc3f33fcf0ff
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 25027189287
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f2c0f703100f4c32ff33ccc3f33c0c0000c003330031
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ffffcf3f33fcfcf3c0cccf30fcf03f
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 25033445367
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c40310000cccf333031
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcff303fc3f30c3b30e3c3b3f3
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 25027061427
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f330c83f33fccc0d00c703133f0000f003c3cf3f3c0d
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 25027141427
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00c7c3133f3cfc0003c00f0f0ffc
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc320fcccff
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 25027053447
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334c0df034c3100c7031f0c4ffcf3f33fcc3f0000c00303c33f3ffc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffff3cfccff3f0c8fcdff34c320fcc0ff
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 25027061447
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcf031f037cfc0000cfc00c4c32
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 25027077447
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dc0c400dc037cfc0000c0033f0031
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffff303ff3f300cf0330fccff3
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 25027101447
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff034c320fcc00d0000cfc00c4c0d
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 25027117447
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330ffc0d0000cfc00c4c32
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 25027133447
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f4c320fcc0310003c0033f0c3d
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 25027141447
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7c3df3f40310000cfc3ff3c31
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0c83f303ffcff
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 25027157447
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32f0cc3f300c4c3d0003c0033f3c3d
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 25027173447
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83f300c400033f3c3d
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 25027197447
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff30c83f333ffc3df3f4ffc0000cfc00c7ffd
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 25033445467
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcf03130cbcfc0000cfc00c7c0e
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 25027045487
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcc320fccffc0000cfc00c7c3f
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 25027061547
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c320fcc00d0000cfc00c40cd
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 25027141547
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd00c7c310000cfc3ff3c3d
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc320fcccff
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 25091053247
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffccccdf334031000300cc0c4c32
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 25091053287
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbfcd30cbccd3034ccd3f34c3100c7031c330000c00300ccf33c31
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ff00fcff3ffcc3f303cf0f3cfcc0ff
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 25091053447
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd3337c313037ccdc0c73fc00c703c0003000c3f0c31
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f0c83f33fcf0ff
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 25091053467
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffccccdf334031000303cc0c4c32
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 25091053487
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8fcd3337ccdff34031c0c70fc000303ccff3c31
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcc3f03fcff30fcf3f3ffcf0ff
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 25091061207
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffccccdf3370310000031c034c32
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 25094269207
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcfccd30cb0310000031333700e
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 25126269207
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f034ccdf33400dc0340310000c00c0c4c0d
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3f33fcfff333cfcf3c0f80f3c3cc3f3
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 25091077207
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303333ccc323f37fcdf0cbc0d3337031000003130c7ccd
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fcff30fcf3f3ffcf0ff
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 25091093287
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fc0f3f0c80330fccfcd3034ccd00c4000003030c30c4c32
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 25091093387
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323334fcd30c8c31000030c00c4f31
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc033fccbcf2ffc83f3
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 25091093487
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccdf0c7c0df334f3cfcf3c3c0000c3c0cf0031
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f33fcccf3f0cbc33f3cfff3
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 25091133247
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcccfdf3f40310003c0cc0c4c32
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 25091133267
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fccf3c0c8c32f3ccc3df0f7c0c0003c0000c4cfd
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 25091133287
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cbcfdf0f4cfd3ff4c3100c7031f330000f003c0cff30c3d
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0fcff3ffcc3f333cfcf3cfcc0ff
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 25091133447
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fffff4c32f0c8cff
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 25091133487
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4cfd3ff7ffc0003c3cf3f0031
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0cc3f3f0fccff
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 25091141207
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7cfd3ff7c3d0000031f0c4cfd
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0c83f303ffcff
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 25091157207
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcc320fcccfd00000313ff7c3f
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 25158245247
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffccc323338031000300cc0c7cce
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 25161453207
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffccc32333b0310000031c037cce
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 25161493207
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cce0fcc00d0000c0000c700d
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 25161533207
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfcfcce0fccff330c803dc0f40310000c00c0c4cce
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 25161573207
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3f0003100000c03300331
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f383f303fcff230c8f3233c8cce
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 25190245227
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8c31f0c4031cf33fccc0c7ccc03330ccc030000c00000cf0303cc
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffff3cfccff3fff8cfef3f8ffe0fcc0ff
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 25190245247
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffccc3233f80310003c0cc0c7cfe
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 25190245287
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3fcc3f3cfcfff3f3f8c3233f80310003c0cc0c7033
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 25190245327
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfe0fcfc0c000000c3030031
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 25190245387
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fcc320003c0c00c4cfe
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 25190245467
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x139880003820272d9b6f3337cb66dbcc00000008a0409c80edbcc0000000040337c800089c027200022b337c80edbcc
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12002f2f939bcdb3cb6be6f36cf2d939b9db3cb6000a000162939b8007cb6be6e001f2daf9b9db3cb6
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270751814530) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c9db36df000136cea9c09c80076c7cdf2001db1c000000b797001336cf358000016f4830000d9d520c0001db3aa7
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679c004b66d9e74e6ed9b679d39b80ed9e7027336cdb7f37ccdb36df001203b679ef9b80ed9e7
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538144671455) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239104726) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136cced9b66d01da002c0038000), (unpackWindows 6 3 5 0x337c8139be6e9cdc0048000), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270751814530) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538144671455) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239104726) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 25190245487
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe30cbc3233fbffc0003c3cf3f0031
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcfc3f03ffcff
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 25190245527
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe30c8cf23fc8ffe
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 25190245567
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33f83f300c4000f0f0c32
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 25190245587
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff3ff83f333fc03130cbcfc0003c3cfff0cfe
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 25193533207
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8cfe0fccc3d0003c0000c7c3d
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 25414245227
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc73ff1c3fc4cff1f3fc40031c00c4c0cc00003000cf03300ff1
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffc0fccc3f3f0fccf3cefcf3833cefffc43032ccf3803f3
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 25414245267
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc7003103fc7c0cc00000c0cc000c70ff1
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffc0fccc3f3f0fccf3cefcf3833ce0c0cb000eccf3803f3
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 25414245347
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3230c4f310fc73cc000300cc330031
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcfcef3cbff233383f3
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 25414245367
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fccce30c8f323f3b3cc00c730c000300cc3303f1
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 25414245547
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf1f0c4cf10fc73fc00c703c0003000c3f0c31
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcfceff38ccef0cbc0ef3383f3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 25414245567
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3f38ff233383f330c80310fc70fc000303ccff0cf2
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 25417493207
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfce0fccf32cf34c32333b30d003700d00c40003000f000fc70cd
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 25417573207
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf43f1c0f433d3f0003100000c03300331
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce0fcc0ff33c8ff2cff4c323cc8cce
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 25420645207
noncomputable def c1433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f1fcfc7c3f10cfc733f100fc703f1000000031c00c4c3f1
noncomputable def c1433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cbfff1000cb00320ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c1433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1433tll c1433tlr
noncomputable def c1433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38f0cefc33833cef033830ce3003bc00e3033b30ce
noncomputable def c1433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fcc3f3f0fcc00fff03cc03f3003cf00f3303cf03f3
noncomputable def c1433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1433trl c1433trr
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1433t⟩
theorem c1433tll_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tll.values = true := by
  decide +kernel
theorem c1433tlr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tlr.values = true := by
  decide +kernel
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1433tll c1433tlr (by decide +kernel) c1433tll_closed c1433tlr_closed
theorem c1433trl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trl.values = true := by
  decide +kernel
theorem c1433trr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433trr.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1433trl c1433trr (by decide +kernel) c1433trl_closed c1433trr_closed
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 25423893207
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c323cc83f1000030000c43cd
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc0ffc3ff03f33cc3f33fcf33f
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 25423973207
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20ff4c3233c833100003c000c43f1
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff33f38cf30fcf03f
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 25430245447
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf1f0c4cf10fc4f3cfcf3c3c0000c3c0cf0031
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcfceff38ccef0cbc0ef3383f3
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 25446245327
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffe0fccf320fc4c3233fbfccfc33cccf0300000030c0c3c30031
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 25446245387
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3ff8f3233f83f30fc7fcc00c7f0c0003c0cf330c32
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 25446245487
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc30320cff83ffe3fff0003100000f0fc3cff00ff1
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff003fcf0fffc3fff3ff
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 25446245527
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff83f303fcff20fc4c3233c8cfe
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 25446245567
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fcc3233f8ffefff00310003c3cf3f03f1
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 25446245587
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcffe0fcccff30c80310fc7cfc0003c3cfff0cfe
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 25452645207
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbc3e33f8c3200000310fc7c32
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f303ffcff
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 25455845207
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcccfe3ff83f1000003130cbc3f
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
