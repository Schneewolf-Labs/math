import SchneewolfMath.BusyBeaver.BB4Partition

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
