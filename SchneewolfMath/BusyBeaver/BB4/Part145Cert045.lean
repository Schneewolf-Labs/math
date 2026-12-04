import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3659M : Machine 4 := unpackMachine4 159508477
noncomputable def c3659tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x76ddb000076d8000ae3b67d86c015db000eda4c2b9db000eda4c739db000eda4c000053b66740c76ddb00000b1c0000000000180000003b667180000050000040c00005000076a0
noncomputable def c3659tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2b9ce01db3de173b6e00007da9000ae01db3de1015ce01db3de1000006cce328100000000ed9952b9ce3b67d86c739ce3b67d86c00000000032812bb6e00007da9
noncomputable def c3659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23975504107628) c3659tll c3659tlr
noncomputable def c3659trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2b9db01db3eba739db01db3eba2bb740000753673b7400007536015db01db3ebadbb76000003820000001db33822bb6e000ed9ed73b6e000ed9ed000a800000382000a801db3c1e
noncomputable def c3659trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x739db000ea753739ce3b678743015db000ea7532b9db000ea753000ae3b678743015ce3b6787432b9d001db3c76739d001db3c76000053b6787232b9ce3b678743
noncomputable def c3659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23983128525942) c3659trl c3659trr
noncomputable def c3659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2033881794166241) c3659tl c3659tr
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1db3000ed3b6670000700000), (unpackWindows 12 4 5 0x76ddb739db2b9db015db73b6e2bb6e739ce2b9ce015ce000ae0000500000), c3659t⟩
theorem c3659tll_closed : every (GhostNGram.checkLocal c3659M c3659S 3) c3659tll.values = true := by
  decide +kernel
theorem c3659tlr_closed : every (GhostNGram.checkLocal c3659M c3659S 3) c3659tlr.values = true := by
  decide +kernel
theorem c3659tl_closed : every (GhostNGram.checkLocal c3659M c3659S 3) c3659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23975504107628) c3659tll c3659tlr (by decide +kernel) c3659tll_closed c3659tlr_closed
theorem c3659trl_closed : every (GhostNGram.checkLocal c3659M c3659S 3) c3659trl.values = true := by
  decide +kernel
theorem c3659trr_closed : every (GhostNGram.checkLocal c3659M c3659S 3) c3659trr.values = true := by
  decide +kernel
theorem c3659tr_closed : every (GhostNGram.checkLocal c3659M c3659S 3) c3659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23983128525942) c3659trl c3659trr (by decide +kernel) c3659trl_closed c3659trr_closed
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 3) c3659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2033881794166241) c3659tl c3659tr (by decide +kernel) c3659tl_closed c3659tr_closed
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 223508477
noncomputable def c3660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c3660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c33b3ce300f3f2c0cb0f20fcb00e
noncomputable def c3660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3660tl c3660tr
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3660t⟩
theorem c3660tl_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tl.values = true := by
  decide +kernel
theorem c3660tr_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tr.values = true := by
  decide +kernel
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3660tl c3660tr (by decide +kernel) c3660tl_closed c3660tr_closed
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 415508477
noncomputable def c3661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10ff4fcc3c30ccc03c4ff00030cf000c00f00fc0c0c
noncomputable def c3661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cf03cc3b0cecf383f2cfcb332c0c8332c3cb00e
noncomputable def c3661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3661tl c3661tr
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3661t⟩
theorem c3661tl_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tl.values = true := by
  decide +kernel
theorem c3661tr_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tr.values = true := by
  decide +kernel
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3661tl c3661tr (by decide +kernel) c3661tl_closed c3661tr_closed
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 479508477
noncomputable def c3662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf43fd3f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f30ec33b3ce0fcb3f2ccc80f2c3cb00e
noncomputable def c3662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3662tl c3662tr
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3662t⟩
theorem c3662tl_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tl.values = true := by
  decide +kernel
theorem c3662tr_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tr.values = true := by
  decide +kernel
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3662tl c3662tr (by decide +kernel) c3662tl_closed c3662tr_closed
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 543508477
noncomputable def c3663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd00c80f13330fcc0fc4ff03030cf000c00f00fc0f0c
noncomputable def c3663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cf03c33b3ce000c00ec0383f2cccb0f2cfcb30e
noncomputable def c3663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3663tl c3663tr
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3663t⟩
theorem c3663tl_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663tl.values = true := by
  decide +kernel
theorem c3663tr_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663tr.values = true := by
  decide +kernel
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3663tl c3663tr (by decide +kernel) c3663tl_closed c3663tr_closed
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 735508477
noncomputable def c3664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13030ccc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c3664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c330fcb00e0ff4ffdc0cb0ce
noncomputable def c3664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3664tl c3664tr
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3664t⟩
theorem c3664tl_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664tl.values = true := by
  decide +kernel
theorem c3664tr_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664tr.values = true := by
  decide +kernel
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3664tl c3664tr (by decide +kernel) c3664tl_closed c3664tr_closed
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 863508477
noncomputable def c3665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c33b3ce30cfff2f0cbcf20fcb00e
noncomputable def c3665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3665tl c3665tr
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3665t⟩
theorem c3665tl_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tl.values = true := by
  decide +kernel
theorem c3665tr_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tr.values = true := by
  decide +kernel
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3665tl c3665tr (by decide +kernel) c3665tl_closed c3665tr_closed
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 1055508477
noncomputable def c3666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10ff4fcc0330ccc03c4ff03030cf000c00f00fc0f0c
noncomputable def c3666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc333ccf3cecc3b0ce00cc00ec0383f2cccb0f2cfc830e
noncomputable def c3666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3666tl c3666tr
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3666t⟩
theorem c3666tl_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666tl.values = true := by
  decide +kernel
theorem c3666tr_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666tr.values = true := by
  decide +kernel
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3666tl c3666tr (by decide +kernel) c3666tl_closed c3666tr_closed
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 1119508477
noncomputable def c3667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f103f4ccc3f300f13fc0c0c00c0cf00fc0f0c
noncomputable def c3667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf30ec33b3ce0fcb3f2c0cb332c3cb00e
noncomputable def c3667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3667tl c3667tr
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3667t⟩
theorem c3667tl_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667tl.values = true := by
  decide +kernel
theorem c3667tr_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667tr.values = true := by
  decide +kernel
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3667tl c3667tr (by decide +kernel) c3667tl_closed c3667tr_closed
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 1183508477
noncomputable def c3668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c33b3ce30cf00ecc383f203cb0f2cfc80ce
noncomputable def c3668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3668tl c3668tr
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3668t⟩
theorem c3668tl_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tl.values = true := by
  decide +kernel
theorem c3668tr_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tr.values = true := by
  decide +kernel
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3668tl c3668tr (by decide +kernel) c3668tl_closed c3668tr_closed
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 2607508477
noncomputable def c3669tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff0f3fc03ff0cffc00ff0c3fc030f0000c33030cc3c0cff0
noncomputable def c3669tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcc33f30f3ccfcf300fccf0f3033cc00f3303cc30f3333cc
noncomputable def c3669tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3669tlll c3669tllr
noncomputable def c3669tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fc43ff103fc70ff133fc4c031003c4ffcc0ff333fccfff3300f1
noncomputable def c3669tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffdc3ff703fd30ff7c3fd303f7c0fd3ffc7fff1300f403fd
noncomputable def c3669tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3669tlrl c3669tlrr
noncomputable def c3669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c3669tll c3669tlr
noncomputable def c3669trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcbf3f2cc3c833f2ccfcbfffd300cb3ffdf3ff43ffd3fff430f2
noncomputable def c3669trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fef03fbfff2003fb00fe0ffcb3ff2c3fc8cff2f3fc8fff2
noncomputable def c3669trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3669trll c3669trlr
noncomputable def c3669trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffeffffbcffe0fffb3ffe03ffb0ffec0ff8c3fef0ff8cffe
noncomputable def c3669trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf0ff3f3fcf0cf3f33cfcc03c30cfcc33cf3cf
noncomputable def c3669trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c3669trrl c3669trrr
noncomputable def c3669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3669trl c3669trr
noncomputable def c3669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c3669tl c3669tr
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3669t⟩
theorem c3669tlll_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tlll.values = true := by
  decide +kernel
theorem c3669tllr_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tllr.values = true := by
  decide +kernel
theorem c3669tll_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3669tlll c3669tllr (by decide +kernel) c3669tlll_closed c3669tllr_closed
theorem c3669tlrl_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tlrl.values = true := by
  decide +kernel
theorem c3669tlrr_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tlrr.values = true := by
  decide +kernel
theorem c3669tlr_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3669tlrl c3669tlrr (by decide +kernel) c3669tlrl_closed c3669tlrr_closed
theorem c3669tl_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c3669tll c3669tlr (by decide +kernel) c3669tll_closed c3669tlr_closed
theorem c3669trll_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669trll.values = true := by
  decide +kernel
theorem c3669trlr_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669trlr.values = true := by
  decide +kernel
theorem c3669trl_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3669trll c3669trlr (by decide +kernel) c3669trll_closed c3669trlr_closed
theorem c3669trrl_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669trrl.values = true := by
  decide +kernel
theorem c3669trrr_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669trrr.values = true := by
  decide +kernel
theorem c3669trr_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c3669trrl c3669trrr (by decide +kernel) c3669trrl_closed c3669trrr_closed
theorem c3669tr_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3669trl c3669trr (by decide +kernel) c3669trl_closed c3669trr_closed
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 2) c3669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c3669tl c3669tr (by decide +kernel) c3669tl_closed c3669tr_closed
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 3887508477
noncomputable def c3670tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d3800fbcad000003b5e5513800fbcad0000000ca06d6b6f3db4c9c16001f7400003ce32812a2dbcf6d3000280076a00151bcf6d30002800040c0000000060000035e7180000ad79d03116b6f3db4c
noncomputable def c3670tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d6980fb8672a2603b60fd16980fb867b5ac7de67d8a8b1f799f645ac7de67da7058000a1fb5a67de7b08a899f79ec245a67de7b080541daf99e82e80000e080001daf38244e0001d6dad3800075ee
noncomputable def c3670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c3670tl c3670tr
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ecfbc9daf01dad79c0038000), (unpackWindows 12 3 5 0xb5ac8b58a8b5ad345a6544ed3822709c1602a00028000), c3670t⟩
theorem c3670tl_closed : every (GhostNGram.checkLocal c3670M c3670S 2) c3670tl.values = true := by
  decide +kernel
theorem c3670tr_closed : every (GhostNGram.checkLocal c3670M c3670S 2) c3670tr.values = true := by
  decide +kernel
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 2) c3670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c3670tl c3670tr (by decide +kernel) c3670tl_closed c3670tr_closed
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 9007508477
noncomputable def c3671tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc003c43c0c00f3033cc00fc00ff0000c030f00f3c0300c
noncomputable def c3671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc803fd300c8cc32330f4c33d000f4c03d030f4cf3d
noncomputable def c3671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3671tll c3671tlr
noncomputable def c3671trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffe0c03c0cfe333f8c3fe03fc800fe003c830f20f3c8c0fe
noncomputable def c3671trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfccc3c3f0f0f03f3c0f0cc3f3f0f
noncomputable def c3671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c3671trl c3671trr
noncomputable def c3671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3671tl c3671tr
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3671t⟩
theorem c3671tll_closed : every (GhostNGram.checkLocal c3671M c3671S 2) c3671tll.values = true := by
  decide +kernel
theorem c3671tlr_closed : every (GhostNGram.checkLocal c3671M c3671S 2) c3671tlr.values = true := by
  decide +kernel
theorem c3671tl_closed : every (GhostNGram.checkLocal c3671M c3671S 2) c3671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3671tll c3671tlr (by decide +kernel) c3671tll_closed c3671tlr_closed
theorem c3671trl_closed : every (GhostNGram.checkLocal c3671M c3671S 2) c3671trl.values = true := by
  decide +kernel
theorem c3671trr_closed : every (GhostNGram.checkLocal c3671M c3671S 2) c3671trr.values = true := by
  decide +kernel
theorem c3671tr_closed : every (GhostNGram.checkLocal c3671M c3671S 2) c3671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c3671trl c3671trr (by decide +kernel) c3671trl_closed c3671trr_closed
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 2) c3671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3671tl c3671tr (by decide +kernel) c3671tl_closed c3671tr_closed
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 15407508477
noncomputable def c3672tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff0f3fc03ff0cffc00ff0c3fc030f0000c3f030cc3c0cff0
noncomputable def c3672tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff33ffccf3f303fcccff300fccc3f30f3cc0cf3333ccfcf30cfcc
noncomputable def c3672tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3672tlll c3672tllr
noncomputable def c3672tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc4f03d0ffc73ff13ffc70ff133fc700f1fc0c400f103fc7cff1
noncomputable def c3672tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffd33ff4f3fdfcff40ffdc0ff4c3fd3c3f7f0fd00ff7c3fd
noncomputable def c3672tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c3672tlrl c3672tlrr
noncomputable def c3672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c3672tll c3672tlr
noncomputable def c3672trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc8fff233fcbcff20ffc8c03203fc8fffd0fff73ffdffff70ff2
noncomputable def c3672trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffb33fec0ff8c3fef0ff8f0fefc3f830fe303fbc0fecc3f803fe
noncomputable def c3672trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c3672trll c3672trlr
noncomputable def c3672trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f3fffbfffecc0ffcffe0fffb0ffefcff80ffe33ffb3ffe
noncomputable def c3672trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff0ffff3fff0cfff33ffcc3fcf0fffc3fcf3ff
noncomputable def c3672trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c3672trrl c3672trrr
noncomputable def c3672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c3672trl c3672trr
noncomputable def c3672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c3672tl c3672tr
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3672t⟩
theorem c3672tlll_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tlll.values = true := by
  decide +kernel
theorem c3672tllr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tllr.values = true := by
  decide +kernel
theorem c3672tll_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3672tlll c3672tllr (by decide +kernel) c3672tlll_closed c3672tllr_closed
theorem c3672tlrl_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tlrl.values = true := by
  decide +kernel
theorem c3672tlrr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tlrr.values = true := by
  decide +kernel
theorem c3672tlr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c3672tlrl c3672tlrr (by decide +kernel) c3672tlrl_closed c3672tlrr_closed
theorem c3672tl_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c3672tll c3672tlr (by decide +kernel) c3672tll_closed c3672tlr_closed
theorem c3672trll_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672trll.values = true := by
  decide +kernel
theorem c3672trlr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672trlr.values = true := by
  decide +kernel
theorem c3672trl_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c3672trll c3672trlr (by decide +kernel) c3672trll_closed c3672trlr_closed
theorem c3672trrl_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672trrl.values = true := by
  decide +kernel
theorem c3672trrr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672trrr.values = true := by
  decide +kernel
theorem c3672trr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c3672trrl c3672trrr (by decide +kernel) c3672trrl_closed c3672trrr_closed
theorem c3672tr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c3672trl c3672trr (by decide +kernel) c3672trl_closed c3672trr_closed
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c3672tl c3672tr (by decide +kernel) c3672tl_closed c3672tr_closed
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 21807508477
noncomputable def c3673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03203ff4cffd00ff40ff1303f4c3fd0ff3033cc03f300ff0000c030f00c03000f1
noncomputable def c3673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffc30ffcc3ff33ff33ff8c3fe03ff8c0fe03fc83ff200ffb303f
noncomputable def c3673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3673tl c3673tr
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3673t⟩
theorem c3673tl_closed : every (GhostNGram.checkLocal c3673M c3673S 2) c3673tl.values = true := by
  decide +kernel
theorem c3673tr_closed : every (GhostNGram.checkLocal c3673M c3673S 2) c3673tr.values = true := by
  decide +kernel
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 2) c3673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3673tl c3673tr (by decide +kernel) c3673tl_closed c3673tr_closed
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 23087508477
noncomputable def c3674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd0ff3000f103fc4300c000c030f003fc033cc
noncomputable def c3674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff30ffccffccffe03fc8c0fe30ffb303f
noncomputable def c3674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3674tl c3674tr
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3674t⟩
theorem c3674tl_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674tl.values = true := by
  decide +kernel
theorem c3674tr_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674tr.values = true := by
  decide +kernel
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3674tl c3674tr (by decide +kernel) c3674tl_closed c3674tr_closed
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 127508477
noncomputable def c3675tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b9c03b6d31ce70000b5473b2001d0d1d9c8007434ce72001d0d000280076a0739c001ecb0002800040c000000006000003627180000ad89d030aec8007434
noncomputable def c3675tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5700edcb92b9c03b72e400000032810001138ca0400000ed895739c001db61d9700076d8ce5c0002d500571db1b542b9c001db6339700076d8
noncomputable def c3675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2033398582100) c3675tll c3675tlr
noncomputable def c3675trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x73ac0002a780541db1a9e000076c4e09d940000a9ece500002a78054000038273ac0000e09d9c80edcb92bb203b72e5cec80edcb9ce7203b72e72eb0000382
noncomputable def c3675trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xae7001575b739c0055d6cae700eb75b739c03add6c0571db375b76720055c8f39c80157232bac03b6718aec801572373b20055c8c002b635723
noncomputable def c3675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987227710902) c3675trl c3675trr
noncomputable def c3675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986154912953) c3675tl c3675tr
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db101dad89c0038000), (unpackWindows 11 3 5 0x19ce5d9cb9d92bb39cb9d9739ce2b9c02b80028000), c3675t⟩
theorem c3675tll_closed : every (GhostNGram.checkLocal c3675M c3675S 2) c3675tll.values = true := by
  decide +kernel
theorem c3675tlr_closed : every (GhostNGram.checkLocal c3675M c3675S 2) c3675tlr.values = true := by
  decide +kernel
theorem c3675tl_closed : every (GhostNGram.checkLocal c3675M c3675S 2) c3675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2033398582100) c3675tll c3675tlr (by decide +kernel) c3675tll_closed c3675tlr_closed
theorem c3675trl_closed : every (GhostNGram.checkLocal c3675M c3675S 2) c3675trl.values = true := by
  decide +kernel
theorem c3675trr_closed : every (GhostNGram.checkLocal c3675M c3675S 2) c3675trr.values = true := by
  decide +kernel
theorem c3675tr_closed : every (GhostNGram.checkLocal c3675M c3675S 2) c3675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987227710902) c3675trl c3675trr (by decide +kernel) c3675trl_closed c3675trr_closed
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 2) c3675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986154912953) c3675tl c3675tr (by decide +kernel) c3675tl_closed c3675tr_closed
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 191508477
noncomputable def c3676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff703d03c43f103f4ccc0f303f000c0cf03030fcc
noncomputable def c3676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc30ffb3fe330f03e03f83f2c0c8cf23fcb0fe
noncomputable def c3676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3676tl c3676tr
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3676t⟩
theorem c3676tl_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tl.values = true := by
  decide +kernel
theorem c3676tr_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tr.values = true := by
  decide +kernel
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3676tl c3676tr (by decide +kernel) c3676tl_closed c3676tr_closed
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 255508477
noncomputable def c3677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f3fe330f03ec0c83f2c3f83f13f300f1303003033c03f033303fd
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3677t⟩
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  decide +kernel
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 447508477
noncomputable def c3678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4c0c00c0cf00fc030c
noncomputable def c3678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3fe330f03ec0c80f20fcb0fe
noncomputable def c3678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3678tl c3678tr
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3678t⟩
theorem c3678tl_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678tl.values = true := by
  decide +kernel
theorem c3678tr_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678tr.values = true := by
  decide +kernel
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3678tl c3678tr (by decide +kernel) c3678tl_closed c3678tr_closed
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 511508477
noncomputable def c3679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf43fd3f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fe0fcb3f2ccc80f2c3cb03e
noncomputable def c3679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3679tl c3679tr
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3679t⟩
theorem c3679tl_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679tl.values = true := by
  decide +kernel
theorem c3679tr_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679tr.values = true := by
  decide +kernel
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3679tl c3679tr (by decide +kernel) c3679tl_closed c3679tr_closed
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 575508477
noncomputable def c3680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdc0c80f13330fcc0fc4ff03030cf000c00f00fc0f0c
noncomputable def c3680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3fb3fe030f03e0cf83f2cccb0f2cfcb33e
noncomputable def c3680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3680tl c3680tr
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3680t⟩
theorem c3680tl_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tl.values = true := by
  decide +kernel
theorem c3680tr_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tr.values = true := by
  decide +kernel
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3680tl c3680tr (by decide +kernel) c3680tl_closed c3680tr_closed
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 1087508477
noncomputable def c3681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03c43f13030ccc00c0cf00fc03cc
noncomputable def c3681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fe0fcb03e03f83fe
noncomputable def c3681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3681tl c3681tr
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3681t⟩
theorem c3681tl_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tl.values = true := by
  decide +kernel
theorem c3681tr_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tr.values = true := by
  decide +kernel
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3681tl c3681tr (by decide +kernel) c3681tl_closed c3681tr_closed
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 1151508477
noncomputable def c3682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3fe33cf03ec0c83f2c3f83f13f300f1303003033c03f033303fd
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3682t⟩
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  decide +kernel
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 1215508477
noncomputable def c3683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c3683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3683tl c3683tr
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3683t⟩
theorem c3683tl_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tl.values = true := by
  decide +kernel
theorem c3683tr_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tr.values = true := by
  decide +kernel
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3683tl c3683tr (by decide +kernel) c3683tl_closed c3683tr_closed
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 69916477
noncomputable def c3684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c4c3cc003c403cc0c33330ccc0f30300ccc3c0000cc03c00030c00c000f00c3c3300c
noncomputable def c3684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0c0fc30033b00cec3f0cc03230ff4003200ff403f1c0fc4c3f1c0ff4c00e
noncomputable def c3684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3684tl c3684tr
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c3684t⟩
theorem c3684tl_closed : every (GhostNGram.checkLocal c3684M c3684S 2) c3684tl.values = true := by
  decide +kernel
theorem c3684tr_closed : every (GhostNGram.checkLocal c3684M c3684S 2) c3684tr.values = true := by
  decide +kernel
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 2) c3684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3684tl c3684tr (by decide +kernel) c3684tl_closed c3684tr_closed
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 73116477
noncomputable def c3685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cc0c330000c0c03000ccc03c030f0000c03030003c330f0
noncomputable def c3685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc700f100fc703f1000c7003100f3303cc30f3000f1
noncomputable def c3685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c3685tll c3685tlr
noncomputable def c3685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x338c03200038c00ec0ff4c3fd003f700fd00ff40032
noncomputable def c3685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fc333f0c3fc3c0f0cc3c30030f00c300f0c0fc3
noncomputable def c3685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c3685trl c3685trr
noncomputable def c3685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c3685tl c3685tr
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c3685t⟩
theorem c3685tll_closed : every (GhostNGram.checkLocal c3685M c3685S 2) c3685tll.values = true := by
  decide +kernel
theorem c3685tlr_closed : every (GhostNGram.checkLocal c3685M c3685S 2) c3685tlr.values = true := by
  decide +kernel
theorem c3685tl_closed : every (GhostNGram.checkLocal c3685M c3685S 2) c3685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c3685tll c3685tlr (by decide +kernel) c3685tll_closed c3685tlr_closed
theorem c3685trl_closed : every (GhostNGram.checkLocal c3685M c3685S 2) c3685trl.values = true := by
  decide +kernel
theorem c3685trr_closed : every (GhostNGram.checkLocal c3685M c3685S 2) c3685trr.values = true := by
  decide +kernel
theorem c3685tr_closed : every (GhostNGram.checkLocal c3685M c3685S 2) c3685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c3685trl c3685trr (by decide +kernel) c3685trl_closed c3685trr_closed
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 2) c3685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c3685tl c3685tr (by decide +kernel) c3685tl_closed c3685tr_closed
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 76316477
noncomputable def c3686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f13c333f0cc00f3030f00c030c0f0000c000f0f03c030cc
noncomputable def c3686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce03f0c000e3003bc00e000cb00323cfc7f3f100ff4c032
noncomputable def c3686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3686tl c3686tr
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3686t⟩
theorem c3686tl_closed : every (GhostNGram.checkLocal c3686M c3686S 2) c3686tl.values = true := by
  decide +kernel
theorem c3686tr_closed : every (GhostNGram.checkLocal c3686M c3686S 2) c3686tr.values = true := by
  decide +kernel
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 2) c3686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3686tl c3686tr (by decide +kernel) c3686tl_closed c3686tr_closed
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 85916477
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13c300cc0f30ff000c033033c0c0c
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c380ce0f3b3f2c0cb332c3c800e
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 89116477
noncomputable def c3688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40cc0f30ff000c0c3033c0c0c
noncomputable def c3688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce0f3b03203c40fd0ff400e
noncomputable def c3688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3688tl c3688tr
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3688t⟩
theorem c3688tl_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tl.values = true := by
  decide +kernel
theorem c3688tr_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tr.values = true := by
  decide +kernel
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3688tl c3688tr (by decide +kernel) c3688tl_closed c3688tr_closed
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 92316477
noncomputable def c3689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30320ff403203c43cc3f303f10330c0c3c30cf000c00f03fc0ccc
noncomputable def c3689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383c3c33b30e03383cec03b3f20038f320ccb332c3c830e
noncomputable def c3689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3689tl c3689tr
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3689t⟩
theorem c3689tl_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tl.values = true := by
  decide +kernel
theorem c3689tr_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tr.values = true := by
  decide +kernel
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3689tl c3689tr (by decide +kernel) c3689tl_closed c3689tr_closed
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 101916477
noncomputable def c3690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f103f4fcc0f333cc03c40ccc330cf000c0c303030ccc
noncomputable def c3690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc30ffb3fe0f0f03e03fb0320ff73fd00fb0fe
noncomputable def c3690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3690tl c3690tr
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3690t⟩
theorem c3690tl_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tl.values = true := by
  decide +kernel
theorem c3690tr_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tr.values = true := by
  decide +kernel
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3690tl c3690tr (by decide +kernel) c3690tl_closed c3690tr_closed
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 108316477
noncomputable def c3691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c403fd00f3303cc003c700cc30330300c000c030f00033030cc
noncomputable def c3691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f0ccfc30c0f800fe03f0c003ec00fb3032300c830323c0c8c03e
noncomputable def c3691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c3691tl c3691tr
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3691t⟩
theorem c3691tl_closed : every (GhostNGram.checkLocal c3691M c3691S 2) c3691tl.values = true := by
  decide +kernel
theorem c3691tr_closed : every (GhostNGram.checkLocal c3691M c3691S 2) c3691tr.values = true := by
  decide +kernel
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 2) c3691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c3691tl c3691tr (by decide +kernel) c3691tl_closed c3691tr_closed
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 117916477
noncomputable def c3692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f300cc33303cc0fc0ff000c00f033c0c0c
noncomputable def c3692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fe0ffb3fe00fb03e0fc43fdc0c80fe
noncomputable def c3692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3692tl c3692tr
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3692t⟩
theorem c3692tl_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692tl.values = true := by
  decide +kernel
theorem c3692tr_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692tr.values = true := by
  decide +kernel
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3692tl c3692tr (by decide +kernel) c3692tl_closed c3692tr_closed
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 124316477
noncomputable def c3693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff43cc3f300f130300cc00c0cf00fc0ccc
noncomputable def c3693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0f0c0fec3f83fe3fc803e03c8cf20fcb03e
noncomputable def c3693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3693tl c3693tr
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3693t⟩
theorem c3693tl_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693tl.values = true := by
  decide +kernel
theorem c3693tr_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693tr.values = true := by
  decide +kernel
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3693tl c3693tr (by decide +kernel) c3693tl_closed c3693tr_closed
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 127516477
noncomputable def c3694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc403cc003c4f0cc0033030ccfc333c00c00030c00cf03c00030003c0c0f00c3c0300c
noncomputable def c3694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0ff0c300f0c30c3003f800c33c30cc03e300c8003e000c8f3f1fcfc403fdc00cbc03e
noncomputable def c3694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3694tl c3694tr
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3694t⟩
theorem c3694tl_closed : every (GhostNGram.checkLocal c3694M c3694S 2) c3694tl.values = true := by
  decide +kernel
theorem c3694tr_closed : every (GhostNGram.checkLocal c3694M c3694S 2) c3694tr.values = true := by
  decide +kernel
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 2) c3694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3694tl c3694tr (by decide +kernel) c3694tl_closed c3694tr_closed
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 130716477
noncomputable def c3695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fdc0c80f100c0cf030300fd
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3695t⟩
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  decide +kernel
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 197916477
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc0320003803ce0033000f1000c030f00c03003fd
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 2) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 201116477
noncomputable def c3697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30f380c300383fdc0c80ce00f403103c4cf000c0c3030300fd
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3697t⟩
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697t.values = true := by
  decide +kernel
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 204316477
noncomputable def c3698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc433f13c333f0cc003c430f00c030c0f0000c000f0f03c030cc
noncomputable def c3698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce03f0cc00ef003800cec00c8c032fcfc403fd000c8000e
noncomputable def c3698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c3698tl c3698tr
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3698t⟩
theorem c3698tl_closed : every (GhostNGram.checkLocal c3698M c3698S 2) c3698tl.values = true := by
  decide +kernel
theorem c3698tr_closed : every (GhostNGram.checkLocal c3698M c3698S 2) c3698tr.values = true := by
  decide +kernel
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 2) c3698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c3698tl c3698tr (by decide +kernel) c3698tl_closed c3698tr_closed
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 213916477
noncomputable def c3699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303383cec3cb032cccb3f203c4c0c3c30cf000c03303fc03fd
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3699t⟩
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  decide +kernel
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 217116477
noncomputable def c3700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0f0c3fdc0c80ce303033100c0cf03fc00f1
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3700t⟩
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  decide +kernel
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 220316477
noncomputable def c3701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0320fc4fcc03c43fd0330c0c3c30cf000c00f03fc0ccc
noncomputable def c3701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383c3c33b30e03383cec03b3f20038f320ccb332c3c830e
noncomputable def c3701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3701tl c3701tr
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3701t⟩
theorem c3701tl_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701tl.values = true := by
  decide +kernel
theorem c3701tr_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701tr.values = true := by
  decide +kernel
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3701tl c3701tr (by decide +kernel) c3701tl_closed c3701tr_closed
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 223516477
noncomputable def c3702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203c43f10ff4c0c33303f000c0cf03fc0fcc
noncomputable def c3702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf030f0f3ce300c303033b0ce0fcb3f2c0383ce
noncomputable def c3702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3702tl c3702tr
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3702t⟩
theorem c3702tl_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702tl.values = true := by
  decide +kernel
theorem c3702tr_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702tr.values = true := by
  decide +kernel
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3702tl c3702tr (by decide +kernel) c3702tl_closed c3702tr_closed
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 229916477
noncomputable def c3703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3030ccc00c0c3033c0fcc
noncomputable def c3703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3fe0f0f3c303fb0fecff7032c0f83fe
noncomputable def c3703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3703tl c3703tr
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3703t⟩
theorem c3703tl_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703tl.values = true := by
  decide +kernel
theorem c3703tr_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703tr.values = true := by
  decide +kernel
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3703tl c3703tr (by decide +kernel) c3703tl_closed c3703tr_closed
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 236316477
noncomputable def c3704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff4c032003c700f100ff700ccf0330300c000c030f000330f0cc
noncomputable def c3704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f0fcfc300ffb03fe03f0fc03e3c0f8003ecc0cbf032c00f830fe
noncomputable def c3704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c3704tl c3704tr
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c3704t⟩
theorem c3704tl_closed : every (GhostNGram.checkLocal c3704M c3704S 2) c3704tl.values = true := by
  decide +kernel
theorem c3704tr_closed : every (GhostNGram.checkLocal c3704M c3704S 2) c3704tr.values = true := by
  decide +kernel
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 2) c3704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c3704tl c3704tr (by decide +kernel) c3704tl_closed c3704tr_closed
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 245916477
noncomputable def c3705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c3705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fecff80fe0ff7032c0fb0fe
noncomputable def c3705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3705tl c3705tr
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3705t⟩
theorem c3705tl_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tl.values = true := by
  decide +kernel
theorem c3705tr_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tr.values = true := by
  decide +kernel
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3705tl c3705tr (by decide +kernel) c3705tl_closed c3705tr_closed
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 252316477
noncomputable def c3706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03c43f13030ccc00c0cf00fc03cc
noncomputable def c3706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3f83fecffb03e33c83f23fc80fe
noncomputable def c3706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3706tl c3706tr
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3706t⟩
theorem c3706tl_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tl.values = true := by
  decide +kernel
theorem c3706tr_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tr.values = true := by
  decide +kernel
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3706tl c3706tr (by decide +kernel) c3706tl_closed c3706tr_closed
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 255516477
noncomputable def c3707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0c80fe0ff80f100c0cf030303fd
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3707t⟩
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707t.values = true := by
  decide +kernel
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 2818716477
noncomputable def c3708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf030c3fdc0c83c300f403103c4cf000c0c3030300fd
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3708t⟩
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  decide +kernel
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 5378716477
noncomputable def c3709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0030f0c00f03c43fd00c0cf03033032
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3709t⟩
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  decide +kernel
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 7938716477
noncomputable def c3710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cfc3cb032cccb3f203c4c0c3c30cf000c03303fc03fd
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3710t⟩
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710t.values = true := by
  decide +kernel
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 9218716477
noncomputable def c3711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fdc0c83c3303033100c0cf03fc00f1
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3711t⟩
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  decide +kernel
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 11778716477
noncomputable def c3712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c30c0c0c3003c3fdc0c8c0c00c0cf003c4003
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3712t⟩
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  decide +kernel
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 15618716477
noncomputable def c3713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff70320f0cc3d33f4c0c00c0cf003c43fd
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3713t⟩
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  decide +kernel
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 18178716477
noncomputable def c3714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc03c0c8ffdfff40030ff40f1c3c7cf000c0cf030333fd
noncomputable def c3714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fffc3cf0cfc330ff0ff
noncomputable def c3714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3714tl c3714tr
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3714t⟩
theorem c3714tl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tl.values = true := by
  decide +kernel
theorem c3714tr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tr.values = true := by
  decide +kernel
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3714tl c3714tr (by decide +kernel) c3714tl_closed c3714tr_closed
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 24578716477
noncomputable def c3715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0c83c303fc0f100c0cf030303fd
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3715t⟩
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715t.values = true := by
  decide +kernel
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 386716477
noncomputable def c3716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f20f0f3320ff7032c3c8c0c3c30cf000c03303fc00f1
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3716t⟩
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716t.values = true := by
  decide +kernel
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 450716477
noncomputable def c3717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c43fdc0c8c0c00c0cf03fc0331
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3717t⟩
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  decide +kernel
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 517916477
noncomputable def c3718tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab3176daa28acc5db6a8a2b2001daa000280076a82ab2001daa000cc5db6a82aac76c7a828ac800050c000b141d4300004507180000000006028ab0000180000a0001430aab6db1ea0
noncomputable def c3718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000838ca04aacedb1574a2b276c55d000cedb1574a2b3b6c55d28ab6db1eb8003276c55d28ab1db1eb8caa9176d4d00091db1eb80025b6c7ae0aac9db1574
noncomputable def c3718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481607894324) c3718tll c3718tlr
noncomputable def c3718trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd8ba4595450000b1e56540000e095453b6d8e501540000e0800036283820000edb639405500ed8e5551403b6394055363dcd90000d8f73255450003cd95514d8f73640553b6d8e5
noncomputable def c3718trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2edb172bcaa9b6c5cac0029db172b000076c500c0006db1403caa876c5cac195362edd25654d8bb7481953b6da46065403b691959500eda465654edb6919545362eb6e
noncomputable def c3718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22873803550) c3718trl c3718trr
noncomputable def c3718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 972949) c3718tl c3718tr
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22ededb13b62d8b9db680ed6c51141c0038000), (unpackWindows 10 3 5 0x28ac955900339551595032a551402a80028000), c3718t⟩
theorem c3718tll_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718tll.values = true := by
  decide +kernel
theorem c3718tlr_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718tlr.values = true := by
  decide +kernel
theorem c3718tl_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481607894324) c3718tll c3718tlr (by decide +kernel) c3718tll_closed c3718tlr_closed
theorem c3718trl_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718trl.values = true := by
  decide +kernel
theorem c3718trr_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718trr.values = true := by
  decide +kernel
theorem c3718tr_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22873803550) c3718trl c3718trr (by decide +kernel) c3718trl_closed c3718trr_closed
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 972949) c3718tl c3718tr (by decide +kernel) c3718tl_closed c3718tr_closed
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
