import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2729M : Machine 4 := unpackMachine4 25187317297
noncomputable def c2729tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38171dbe6eda000e7b4002800048e000a000e6976dddeb7c540000000ca04fb680039eddb76b8df1536dd800bc4401f6b8df1536dd800018000000000600054800018001f6002f11007ddeb7c54
noncomputable def c2729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb66000163c000017179700017adce0dbb6d6f5df60000b8bce0c059800058f6edb1bd77d9bb68171df63edb1bd77d9bb68000df6000f5bd7778fb68000df63eda05c77d8fb6d6f5df6
noncomputable def c2729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013931486) c2729tll c2729tlr
noncomputable def c2729trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfbc46f5edf3ef005c7b7dbbc0171edf3eda002e33f6ddd6f5bb7000a002e33dbb6800b8cfdb771bd6edf6dd8171bb701f71bd6eddbbc0000eaf00015bd6e7cfbc0000eaf01f605c6edc07dd6f5bb7
noncomputable def c2729trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3edb7adebbdbb6deb7aef6edab8debbc003ae37aef3edab8debbc003deb7aef01f77af5b8c07dae3d6e3db76b8f5b8c07d801d6e33ef15bd7b7dbbc56f5edfdb760075b8f6dddebd6e3
noncomputable def c2729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905966145247) c2729trl c2729trr
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74406815) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17add71bd6f58dea05c40058000), (unpackWindows 7 3 5 0x1b6ec07db76d3eda001c0028000), c2729t⟩
theorem c2729tll_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tll.values = true := by
  decide +kernel
theorem c2729tlr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tlr.values = true := by
  decide +kernel
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013931486) c2729tll c2729tlr (by decide +kernel) c2729tll_closed c2729tlr_closed
theorem c2729trl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729trl.values = true := by
  decide +kernel
theorem c2729trr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729trr.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905966145247) c2729trl c2729trr (by decide +kernel) c2729trl_closed c2729trr_closed
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74406815) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 25187317357
noncomputable def c2730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf3680039e56cda000e794000000328101f358d6d126dcd635b44000a000e6966dc800bb4401f2b8d6d126dc800018000000000600054800018001f2002ed126dcae35b44
noncomputable def c2730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6cda05c7358003c6b1cd66cda00032b80038171cbe3cda05c7359b36c6b69e5000a0001238003c6b69e53cda05da795b3681769e53cdb1ada794f368000cae
noncomputable def c2730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941058533) c2730tll c2730tlr
noncomputable def c2730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800b8cf3cda002e33c079c6b1ab701e605c6ade6d98171ab79b671ac6ade6d9800058f000005c5e5c00056353836cdb1ac73580002e2f3830166000163c00046b1a9f
noncomputable def c2730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e758d5b6e6d9d6356db9b66002db6c079ae356db9b66b8d5b6cf36d6358cf6cdb58d633db36ae358cf000eb8d633cf36ae358cf000f58d633c079800b6db
noncomputable def c2730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870055651535) c2730trl c2730trr
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045496011990) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1aae358d6205c40058000), (unpackWindows 7 3 5 0x136cc079b66d3cda001c0028000), c2730t⟩
theorem c2730tll_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tll.values = true := by
  decide +kernel
theorem c2730tlr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tlr.values = true := by
  decide +kernel
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941058533) c2730tll c2730tlr (by decide +kernel) c2730tll_closed c2730tlr_closed
theorem c2730trl_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730trl.values = true := by
  decide +kernel
theorem c2730trr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730trr.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870055651535) c2730trl c2730trr (by decide +kernel) c2730trl_closed c2730trr_closed
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045496011990) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 25187317477
noncomputable def c2731tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3281000a000e69779dae2dcd401f6dab735379db6adcd401f6002f31379d800bcc4000000006000548000180de76000060007dae2dcd4
noncomputable def c2731tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33bcd5b5db6000e05c76f8fbcc5b5db6cef316d76d8fbcd5b5db6cef200036b8fbc8171db6cef2000e7b4002800048e3ef200036bb3bc8171db6
noncomputable def c2731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081392249325) c2731tll c2731tlr
noncomputable def c2731trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbc800b8cfcef2002e33c00045b5b9f000156d6e7c002800b8cf0166000163f799800058f000f56d77780002e2f3830000dadce0c0000171797
noncomputable def c2731trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbcb6adaefcef2dab6bbcfbcae2daefcef2b8b6bbc003b6adaef01f756d5b9f79dd5b56e7de7605c5b9c07dc5b56e7de7716d5b9c003ae2daef
noncomputable def c2731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33690162919) c2731trl c2731trr
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012620766) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156d62da81716d5ab8b40058000), (unpackWindows 7 3 5 0x1bcec07de7793ef2001c0028000), c2731t⟩
theorem c2731tll_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tll.values = true := by
  decide +kernel
theorem c2731tlr_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tlr.values = true := by
  decide +kernel
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081392249325) c2731tll c2731tlr (by decide +kernel) c2731tll_closed c2731tlr_closed
theorem c2731trl_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731trl.values = true := by
  decide +kernel
theorem c2731trr_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731trr.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33690162919) c2731trl c2731trr (by decide +kernel) c2731trl_closed c2731trr_closed
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012620766) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 25187317497
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf03f0c0f833fe0fff8fffc003c4f0fc000c0f0303cff030fd
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 25379317257
noncomputable def c2733tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33300cccffc0fff0fffc0cff0f3fc00ff0000c0f030c3fc03ff0
noncomputable def c2733tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcccff330fcc33f33cfcc3cf33f3ccf0330f0ccfc3300fcc
noncomputable def c2733tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c2733tlll c2733tllr
noncomputable def c2733tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc4003d0ffc73ff13ffc70ff133fc700f1fff3000f103fc7cff1
noncomputable def c2733tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffd33ff4c3fdf0ff40ffdcc3f403fdf00f7c0fd0c3f703fd
noncomputable def c2733tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2733tlrl c2733tlrr
noncomputable def c2733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2733tll c2733tlr
noncomputable def c2733trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfff8fffe3cffbf3fe0fff8303e0cff8fffd0fff73ffdffff733fe
noncomputable def c2733trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff30ffcc0ff3c3fcccff3ccfccf3f30c0cf30330cfcff3f3
noncomputable def c2733trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c2733trll c2733trlr
noncomputable def c2733trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3ffcc3fc03ffc0ffcc0fff03ff303f3ffcffff33c0fc30ff
noncomputable def c2733trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffffffffcfff0ffff3fff03fff0fffccffcf3fffcffccfff
noncomputable def c2733trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c2733trrl c2733trrr
noncomputable def c2733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c2733trl c2733trr
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2733t⟩
theorem c2733tlll_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tlll.values = true := by
  decide +kernel
theorem c2733tllr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tllr.values = true := by
  decide +kernel
theorem c2733tll_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c2733tlll c2733tllr (by decide +kernel) c2733tlll_closed c2733tllr_closed
theorem c2733tlrl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tlrl.values = true := by
  decide +kernel
theorem c2733tlrr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tlrr.values = true := by
  decide +kernel
theorem c2733tlr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2733tlrl c2733tlrr (by decide +kernel) c2733tlrl_closed c2733tlrr_closed
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2733tll c2733tlr (by decide +kernel) c2733tll_closed c2733tlr_closed
theorem c2733trll_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733trll.values = true := by
  decide +kernel
theorem c2733trlr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733trlr.values = true := by
  decide +kernel
theorem c2733trl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c2733trll c2733trlr (by decide +kernel) c2733trll_closed c2733trlr_closed
theorem c2733trrl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733trrl.values = true := by
  decide +kernel
theorem c2733trrr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733trrr.values = true := by
  decide +kernel
theorem c2733trr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c2733trrl c2733trrr (by decide +kernel) c2733trrl_closed c2733trrr_closed
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c2733trl c2733trr (by decide +kernel) c2733trl_closed c2733trr_closed
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 25379317277
noncomputable def c2734tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x136e800bd440152b8bec7252c800bd44b4b2002f513bae8000180000000006000548000180ceba000060000045e7180
noncomputable def c2734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb774000ebd40028003aa59674000ebd40000003281b4a4b8b65913692e2d9642a6cb8b65d00003ce3281
noncomputable def c2734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553674914148) c2734tll c2734tlr
noncomputable def c2734trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a800058f4da405c72d8a9b0171ebe0000b8bce0e5290171cb6000b179d23a59d0000eaeb7740003abad290171cb6
noncomputable def c2734trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dba05c5bae52c81716ebb4b205c5bae59d000b8d7eeaa000163c0000171797000a002e35eddd000b8d7
noncomputable def c2734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3550461560207) c2734trl c2734trr
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1715c5e002e2f38000), (unpackWindows 12 3 5 0x4dbb6eea59d5a5994b254d93695a5294a402a40028000), c2734t⟩
theorem c2734tll_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tll.values = true := by
  decide +kernel
theorem c2734tlr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tlr.values = true := by
  decide +kernel
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553674914148) c2734tll c2734tlr (by decide +kernel) c2734tll_closed c2734tlr_closed
theorem c2734trl_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734trl.values = true := by
  decide +kernel
theorem c2734trr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734trr.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3550461560207) c2734trl c2734trr (by decide +kernel) c2734trl_closed c2734trr_closed
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 25379317377
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f7cccff300f10fc3ff000c3c30f3c3c0c
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ff83f330f8f3e33fbc3f
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 25379317457
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffbfffd0c0fbf0fdfc0f430fdfcff400f13cff0fffc3c3f000303c0c00ff0fc3f00ff1
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0ffffc3fc30ff3c3fcf03ffc0cc0ff3fc0fc03ff
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 25379317477
noncomputable def c2737tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xde76dab73500000003281de76b8b735379d800bcc44df6b8b735137db6adcd40152dabee7000055e71800152b8bee7379d80001800000000060005480001800001179c60137d800bcc4
noncomputable def c2737tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33bcc5b5db6bef356d76db3bc8171db6cef200036bafbc8171db6bef316d76d8002c5e748e000b579d23b3bc80039ed000a000e696fbc80039ed000a000123afbc8000dae
noncomputable def c2737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63844993) c2737tll c2737tlr
noncomputable def c2737trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2fbc800b8cfcef2002e33c002b6adaa7000005c5e5c00055b5797000a002e33c00036af3830166000163ca9bd5b5dbe2a6e05c76f8a9bc5b5dbe0000b8bce0f799800058f
noncomputable def c2737trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2fbcb6adaefcef2dab6bbf3bcae2daef2a6eb8b6bbefbcae2daef2a6edab6bbf79dc5b56e74df756d5b9f79d81716e7015356d5b7d37d81716e74df716d5b9f79dd5b56e7
noncomputable def c2737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22755890911) c2737trl c2737trr
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555383270838) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156d62da81716d5eb8bdb56ae2d0017579e2f38000), (unpackWindows 8 3 5 0xde769bef3bcdf792a6e02a40028000), c2737t⟩
theorem c2737tll_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tll.values = true := by
  decide +kernel
theorem c2737tlr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tlr.values = true := by
  decide +kernel
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63844993) c2737tll c2737tlr (by decide +kernel) c2737tll_closed c2737tlr_closed
theorem c2737trl_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737trl.values = true := by
  decide +kernel
theorem c2737trr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737trr.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22755890911) c2737trl c2737trr (by decide +kernel) c2737trl_closed c2737trr_closed
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555383270838) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 25379317577
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3f33fcffe30f8cfe0fcc3f1fff00f1f0f0030f0c03f0f3f0cfd
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 25443317257
noncomputable def c2739tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f400f103fc4f3cc000c0f0303c330ffcc
noncomputable def c2739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc33fe0fff83ffd0c3f7c3fdf3ff4303e
noncomputable def c2739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2739tll c2739tlr
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffc3fffcfffc0fffccffcf3fff3ffc03ff0c3ff30ff3c0fc0ff33ffcf303ff03ffc3ff
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2739t⟩
theorem c2739tll_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tll.values = true := by
  decide +kernel
theorem c2739tlr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tlr.values = true := by
  decide +kernel
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2739tll c2739tlr (by decide +kernel) c2739tll_closed c2739tlr_closed
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 25443317457
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33feffff4303efc3f430fd3c3f7f3fd03fc4fffc003c4f0fc000c0f0303cff3f03d
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0ffffc3fc30ff3c3fcf03ffc0cc0ff3fc0fc03ff
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 25507637217
noncomputable def c2741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff0fc3f330fc0ff0f08cfd0ff40f100c3c3003f4c3e
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2741t⟩
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  decide +kernel
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 25507957217
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0ffc3f3f0fc0ff33f43c200c3c3003c4c3e
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 25508277217
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f133f4ffdfcc3cf000c3c300cc3ff0
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3cf83f3f0fccff
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 25508597217
noncomputable def c2744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08cfd3ff4002f3c3ff000c3c30fcc00f1
noncomputable def c2744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f30f8f3e0fcccff
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2744t⟩
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  decide +kernel
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 25508757217
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cfd3ff40c2f3c3ff000c3c30fcc00f1
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f3cf83330fcccff
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 25509237217
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f8ffd0fc80f100c3c3033f43f3
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 25509557217
noncomputable def c2747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f3f0fccff33f43f200c3c3003c4c3e
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2747t⟩
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  decide +kernel
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 25510197217
noncomputable def c2748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f3f0fccff33f43f200c3c3003c4c3e
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2748t⟩
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  decide +kernel
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 25510357217
noncomputable def c2749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f3f0fccff33f43f200c3c3003c4c3e
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2749t⟩
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  decide +kernel
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 35333257
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcc003c4f3cc3c33003cc03f30f3f003fc0f0f0000c0f03000fc0fff0
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe0fff83ffd03ff7cffd0c0f803fdf0ff7c0fdf00f400fd0c3f433fd
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 99973277
noncomputable def c2751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f800333f700230fb3cc03c4c0c00c3c300f330f1
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2751t⟩
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  decide +kernel
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 163973277
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303f80033008cfdc008c3e03c73cc00c4c0c00c3c300f330f1
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 227973277
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe000f00233f400230fb3cc03c4c0c00c3c300f330f1
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 291973277
noncomputable def c2754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f800333f700230fb3cc03c4c0c00c3c300f330f1
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2754t⟩
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  decide +kernel
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 419973277
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4fccff300f130303cc00c3030f0c33cc
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f80fec3fb002f3c4cfdf3f4c3e
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 483973277
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7fcc00c70310f333cc00c3c303030fcc
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00cc3e03fb0fec008c02c3c4cfdf3f7c02
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 547973277
noncomputable def c2757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe000f00233f400230fb3cc03c4c0c00c3c300f330f1
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2757t⟩
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  decide +kernel
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 739973277
noncomputable def c2758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c0fc33f000c0c30f0c0ff0
noncomputable def c2758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7fcc0f333cc3f300f1
noncomputable def c2758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2758tll c2758tlr
noncomputable def c2758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c2758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c2758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2758trl c2758trr
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2758t⟩
theorem c2758tll_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tll.values = true := by
  decide +kernel
theorem c2758tlr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tlr.values = true := by
  decide +kernel
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2758tll c2758tlr (by decide +kernel) c2758tll_closed c2758tlr_closed
theorem c2758trl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758trl.values = true := by
  decide +kernel
theorem c2758trr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758trr.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2758trl c2758trr (by decide +kernel) c2758trl_closed c2758trr_closed
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 803973277
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fcc30c43cc00c3c3030333cc
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303fb0fe00cfc0233f7cfdc008c3e
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 867973277
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf03330fb00230080fec3c73cc03c4c0c00c3c300f30cfd
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 931973277
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c3c3030333cc
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc0fef3f700230fb0fe
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 1059973277
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30c0cf0300f000c3c30c3c03cc
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f803303fb0fe33fbcfdc00bff1cfc4ff133f4c3e
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 1123973277
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f803333f700230fb3cc03c4c0c00c3c300f330f1
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 292773277
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0303fb00230f8003c3c73cc03c4c0c00c3c300f30cfd
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 484773277
noncomputable def c2765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0cf030ff00fc33f0ffc30f033c3c3000c0c3003c3cf0
noncomputable def c2765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc73cc3f33cccc330ccc0f33fcc
noncomputable def c2765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2765tll c2765tlr
noncomputable def c2765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdc00b3fdf3f43fd3ff40fdc3f4c3d00f703df0f4cfd
noncomputable def c2765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cff8ffefff8cfef3f80fec0f8c3ec3f83fe
noncomputable def c2765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2765trl c2765trr
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2765t⟩
theorem c2765tll_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tll.values = true := by
  decide +kernel
theorem c2765tlr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tlr.values = true := by
  decide +kernel
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2765tll c2765tlr (by decide +kernel) c2765tll_closed c2765tlr_closed
theorem c2765trl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trl.values = true := by
  decide +kernel
theorem c2765trr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trr.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2765trl c2765trr (by decide +kernel) c2765trl_closed c2765trr_closed
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 548773277
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c0fc33f000c0c30f0c0ff0
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f1cf30fccff303f1
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb00200fb03ecff4ffd33f7cfd0ff7ffd
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cffefff8c03f3f83fe03fb0fe33fb3fe
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 932773277
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff303cc00c3c3030333cc
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30ccc3e33f7cfdc0080fe
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 1188773277
noncomputable def c2768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf00230f80fe0f300f100c3c303030cfd
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2768t⟩
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  decide +kernel
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 101573277
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4fccff300f130303cc00c3030f0c33cc
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f0f80fec3fb032f3c4cfdf3f4c3e
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 165573277
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fccc0c43cc00c3c3030333cc
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303fb0fe300cc3233f7cfdc0c8c3e
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 229573277
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c0333f703230fb3cc03c4c0c00c3c300f330f1
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 293573277
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0303fb03230f8003c3c73cc03c4c0c00c3c300f30cfd
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 421573277
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0330f80fe00cb0f133f7032cf30c0c0f3000c00c3c30c0300f1
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 485573277
noncomputable def c2774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c2774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7fcc03c70f10f333ccf030cccf330fcc
noncomputable def c2774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2774tll c2774tlr
noncomputable def c2774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7cfd0ff73fd03f70fdffc403dc0f4cfd
noncomputable def c2774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe300c3fecff8ffec3f8cfec0f8c3e03fbcfe
noncomputable def c2774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2774trl c2774trr
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2774t⟩
theorem c2774tll_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tll.values = true := by
  decide +kernel
theorem c2774tlr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlr.values = true := by
  decide +kernel
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2774tll c2774tlr (by decide +kernel) c2774tll_closed c2774tlr_closed
theorem c2774trl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trl.values = true := by
  decide +kernel
theorem c2774trr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trr.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2774trl c2774trr (by decide +kernel) c2774trl_closed c2774trr_closed
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 549573277
noncomputable def c2775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c0fc33f000c0c30f0c0ff0
noncomputable def c2775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1ff300f10f333cc3f330f1
noncomputable def c2775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2775tll c2775tlr
noncomputable def c2775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fbffdc0c803e0ff73fdc3f4cfdf3f4ffd
noncomputable def c2775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c2775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2775trl c2775trr
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2775t⟩
theorem c2775tll_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tll.values = true := by
  decide +kernel
theorem c2775tlr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tlr.values = true := by
  decide +kernel
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2775tll c2775tlr (by decide +kernel) c2775tll_closed c2775tlr_closed
theorem c2775trl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trl.values = true := by
  decide +kernel
theorem c2775trr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trr.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2775trl c2775trr (by decide +kernel) c2775trl_closed c2775trr_closed
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 741573277
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3333f703230fb3cc03c4c0c00c3c300f330f1
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 805573277
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fccf0c43cc00c3c3030333cc
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe30cfc3233f7cfdc0c8c3e
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 869573277
noncomputable def c2778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c3c3030333cc
noncomputable def c2778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30ccc3ef3f7032f0c80fe
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2778t⟩
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tl.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tr.values = true := by
  decide +kernel
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 933573277
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff303cc00c3c3030333cc
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30ccc3e33f7cfdc0c80fe
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 1061573277
noncomputable def c2780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc333ff03033c0c0fc33f000c0c30f0c0ff0
noncomputable def c2780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13f33fccf3303cccf300f1
noncomputable def c2780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2780tll c2780tlr
noncomputable def c2780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c2780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c2780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2780trl c2780trr
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2780t⟩
theorem c2780tll_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tll.values = true := by
  decide +kernel
theorem c2780tlr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tlr.values = true := by
  decide +kernel
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2780tll c2780tlr (by decide +kernel) c2780tll_closed c2780tlr_closed
theorem c2780trl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780trl.values = true := by
  decide +kernel
theorem c2780trr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780trr.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2780trl c2780trr (by decide +kernel) c2780trl_closed c2780trr_closed
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 1125573277
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c0fc33f000c0c30f0c0ff0
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7fcc0f333cc3f300f1
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 1189573277
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe30ccc3e33f703203fb3cc03c4c0c00c3c300f330f1
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 486373277
noncomputable def c2783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c30c0cf030ff00fc33f0ffc0cf003c30f03cc003030c3c30fcc3cf0
noncomputable def c2783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d3fc7ff10fc40f1c3c73f13f303cccf30ccc03330ccf333fcc
noncomputable def c2783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2783tll c2783tlr
noncomputable def c2783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fb3f200fb332fff7032c3cb3fdf3f43fdc3f4f3dfcf40fd33f4ffd
noncomputable def c2783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3f30cfc3fffb3fe3ff8cc3f3fb0fe33f8f3e0cfb33e03f83fe
noncomputable def c2783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2783trl c2783trr
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2783t⟩
theorem c2783tll_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tll.values = true := by
  decide +kernel
theorem c2783tlr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tlr.values = true := by
  decide +kernel
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2783tll c2783tlr (by decide +kernel) c2783tll_closed c2783tlr_closed
theorem c2783trl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trl.values = true := by
  decide +kernel
theorem c2783trr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trr.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2783trl c2783trr (by decide +kernel) c2783trl_closed c2783trr_closed
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 550373277
noncomputable def c2784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf030ccc3fc3ff03033cf00fc3c3000c0c3033c33f0
noncomputable def c2784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103f43f1cfc4ff1ff300f10f333cc3f330f1
noncomputable def c2784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2784tll c2784tlr
noncomputable def c2784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb032c0f8c3ecff4ffd33f7cfd0ff7ffd
noncomputable def c2784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f3fe3ffbffe33fbcfefcf80fec3f83fe
noncomputable def c2784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2784trl c2784trr
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2784t⟩
theorem c2784tll_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tll.values = true := by
  decide +kernel
theorem c2784tlr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tlr.values = true := by
  decide +kernel
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2784tll c2784tlr (by decide +kernel) c2784tll_closed c2784tlr_closed
theorem c2784trl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784trl.values = true := by
  decide +kernel
theorem c2784trr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784trr.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2784trl c2784trr (by decide +kernel) c2784trl_closed c2784trr_closed
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 1190373277
noncomputable def c2785tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c0fc33f000c0c30f0c0ff0
noncomputable def c2785tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1ff300f10f333cc3f330f1
noncomputable def c2785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2785tll c2785tlr
noncomputable def c2785trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbffdc0cb03e0ff73fdc3f4cfdf3f4ffd
noncomputable def c2785trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fec3f8cfef3fb3fe
noncomputable def c2785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2785trl c2785trr
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2785t⟩
theorem c2785tll_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tll.values = true := by
  decide +kernel
theorem c2785tlr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tlr.values = true := by
  decide +kernel
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2785tll c2785tlr (by decide +kernel) c2785tll_closed c2785tlr_closed
theorem c2785trl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785trl.values = true := by
  decide +kernel
theorem c2785trr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785trr.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2785trl c2785trr (by decide +kernel) c2785trl_closed c2785trr_closed
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 2659333297
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13f33fcc03c7c0c0f300f000c3c30c3c33cc
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ccfef3fb00333f7cfd3fc7ff100f4c3e
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 2851333297
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13f33fcc03c7c0c0f300f000c3c30c3c33cc
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff3f8003c00fcfd30f803d3fc7ff133f4cfe
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 2979333297
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0030033c303e000f430fd0c3f803cc003c400f0000c0f0303c03003f1
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 3299333297
noncomputable def c2789tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d796de0f00f580799245bd601e649000065b783c000001de0500f58000924000000006017238000180015600006016f58000924
noncomputable def c2789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ae4000f27400000032810428000123572a000048d7ae400277400080f29dd003d601e5b216f580796c800200027741eb80f29dd0
noncomputable def c2789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577836050492) c2789tll c2789tlr
noncomputable def c2789trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd604edf240f5e53b7c15bd794edf040f5813b7c95c2801e52d4000013b7c1001e3cb6eb5eb78f2dbad042801e52d4000653b7c1
noncomputable def c2789trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eb90003a670020000e97c0080f2da5f7ae03cb697deb78f295ee001e00257b9eb780095ee001e3ca57b9eb90000383
noncomputable def c2789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2789trl c2789trr
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103917) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f2d1e5200240018000), (unpackWindows 9 3 5 0x3d727ae00041eb7800f5bd607ac0028000), c2789t⟩
theorem c2789tll_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tll.values = true := by
  decide +kernel
theorem c2789tlr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tlr.values = true := by
  decide +kernel
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577836050492) c2789tll c2789tlr (by decide +kernel) c2789tll_closed c2789tlr_closed
theorem c2789trl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789trl.values = true := by
  decide +kernel
theorem c2789trr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789trr.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2789trl c2789trr (by decide +kernel) c2789trl_closed c2789trr_closed
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103917) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 3491333297
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f13f33fccc3c7c0c0f300f000c3c30c3c33cc
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc0ccc33f0ccc3e33f8cfdffc403df3f7cfe
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 3683333297
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f13f33fccc3c7c0c0f300f000c3c30c3c33cc
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fcfef0f8cfec0cccfdf3f7ff1cfc4ff100f4c3e
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 3875493297
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff1c03c40ff1f0f3003ccc0f3000f13c33303f0f0fc0f030000c0303000fc3f0cc
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cff003c00cfccff8303e0cffbf3fec000830fdcc3f400fd3ffc7fff1c03f4003e
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 3875653297
noncomputable def c2793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3f03c333f0cc00fc303f0000c030303c0c0c3f0
noncomputable def c2793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1c03c40ff1c3fc4c03130f33c3cc000c400f1
noncomputable def c2793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c2793tll c2793tlr
noncomputable def c2793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00830fdcc3f70002fffc400fd0ffc73ff13ffc700fd
noncomputable def c2793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cffcffbc00f0033f33fe000f8303e0cff8f3fe
noncomputable def c2793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2793trl c2793trr
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2793t⟩
theorem c2793tll_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tll.values = true := by
  decide +kernel
theorem c2793tlr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tlr.values = true := by
  decide +kernel
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c2793tll c2793tlr (by decide +kernel) c2793tll_closed c2793tlr_closed
theorem c2793trl_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793trl.values = true := by
  decide +kernel
theorem c2793trr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793trr.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2793trl c2793trr (by decide +kernel) c2793trl_closed c2793trr_closed
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 3875813297
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fc40ff1c3fc400f1c0f33c3ccc03c7f0ccf0fc0f0cc00fc000300c0c0f030c0fc003cc
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cff003c00cfccff8303e0cffbf3fec000b30fd0000b00fdfffc400fd0c3f4003e
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 3876293297
noncomputable def c2795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc00f33c3f0c0fc0c3f03c330f030fc0c3c030000c0c0300c0c003f0
noncomputable def c2795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f103fc730f1c03c430f13c3c4f3ccfcf3033cc30f33c3ccccf3000f1
noncomputable def c2795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c2795tll c2795tlr
noncomputable def c2795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fdc000b30fdc03f430fd3c3f4fff1fffc43ff133fc7cff1cffc400fd
noncomputable def c2795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033c00cffcffbc00fc033c33feccff8f03ec00f8303efc0f8f3fe
noncomputable def c2795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2795trl c2795trr
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2795t⟩
theorem c2795tll_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tll.values = true := by
  decide +kernel
theorem c2795tlr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tlr.values = true := by
  decide +kernel
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c2795tll c2795tlr (by decide +kernel) c2795tll_closed c2795tlr_closed
theorem c2795trl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trl.values = true := by
  decide +kernel
theorem c2795trr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trr.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2795trl c2795trr (by decide +kernel) c2795trl_closed c2795trr_closed
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 3876613297
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd00f3000f103fc403f0000c030303c0c0f0cc
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c33fef003c003ec000bc0023c008303e
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 3877093297
noncomputable def c2797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff1c03c40ff1f0f3003ccc0f3000f13c33303f0f0fc0f030000c0303000fc3f0cc
noncomputable def c2797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cff003c00cfccff8303e0cffbf3fec00c830fdcc3f400fd3ffc7fff1c03f4003e
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2797t⟩
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tl.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tr.values = true := by
  decide +kernel
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 3877253297
noncomputable def c2798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc333c3f03c33003f0000c030303c0c303f0
noncomputable def c2798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc700f103fc7f031c0f33c3cc0c0c400f1
noncomputable def c2798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c2798tll c2798tlr
noncomputable def c2798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cb30fdc00cb00fd3ffc7fff1003f430fd
noncomputable def c2798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033fc00f0033f33fe000f8303e0cffbf3fe
noncomputable def c2798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2798trl c2798trr
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2798t⟩
theorem c2798tll_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tll.values = true := by
  decide +kernel
theorem c2798tlr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tlr.values = true := by
  decide +kernel
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c2798tll c2798tlr (by decide +kernel) c2798tll_closed c2798tlr_closed
theorem c2798trl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798trl.values = true := by
  decide +kernel
theorem c2798trr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798trr.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2798trl c2798trr (by decide +kernel) c2798trl_closed c2798trr_closed
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 3877413297
noncomputable def c2799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc333c3f03c33003f0000c030303c0c303f0
noncomputable def c2799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc70ff1f3fc700f1c0f33c3cc003c40ff1
noncomputable def c2799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c2799tll c2799tlr
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033fc00f0033f33fe0c0f833fefcffbf0320c0c8f032cc3f400fdc03f430fdc00c8003e
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2799t⟩
theorem c2799tll_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tll.values = true := by
  decide +kernel
theorem c2799tlr_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tlr.values = true := by
  decide +kernel
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c2799tll c2799tlr (by decide +kernel) c2799tll_closed c2799tlr_closed
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 3878053297
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc7c0f103fc400f1c0f33c3ccc03c7f0ccf0fc0f0cc00fc000300c0c0f030c0fc003cc
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033fc00f0033f33fecc0f833fefcff8003ecc3f70032c03f4fff1fffc400fd0c3f4303e
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 3878213297
noncomputable def c2801tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f30f0ccfc33003cc00fc303f0000c030303c0c3c3f0
noncomputable def c2801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f7cff13ffc7fff1c03c40ff13cf33f3cc003c70ff1
noncomputable def c2801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2801tll c2801tlr
noncomputable def c2801trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff8003ec00f8303ef03c8f3f20c3f730fdc00cbf3f2
noncomputable def c2801trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cff003c00cfc033cfffefcff83ffecfffbfffe
noncomputable def c2801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c2801trl c2801trr
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2801t⟩
theorem c2801tll_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tll.values = true := by
  decide +kernel
theorem c2801tlr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tlr.values = true := by
  decide +kernel
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2801tll c2801tlr (by decide +kernel) c2801tll_closed c2801tlr_closed
theorem c2801trl_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trl.values = true := by
  decide +kernel
theorem c2801trr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trr.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c2801trl c2801trr (by decide +kernel) c2801trl_closed c2801trr_closed
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 7715333297
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf30f8cfd3ff4f3e0f33cf0ffc033000c3c30fcc00f1
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 8995653297
noncomputable def c2803tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f003fc033f0ccfc0f3f0cc3c0f0f0000c0f0300c3c3f0f0
noncomputable def c2803tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfccf3f33c3cc3cf300fcc3c33003cccffc0fff0fffc0c3cc
noncomputable def c2803tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2803tlll c2803tllr
noncomputable def c2803tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3313ccc7f03100cc4c331300c7c031cff30ffccfff30f031
noncomputable def c2803tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f7ff31003c40ff10fcc73f3103cc4cf31f3cc4ff31
noncomputable def c2803tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2803tlrl c2803tlrr
noncomputable def c2803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2803tll c2803tlr
noncomputable def c2803trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7c3fd0cff733fdcc3f403fd303f7c0fd0c3f4c3fd
noncomputable def c2803trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c2fc30b3002fc00830c2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2803trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2803trll c2803trlr
noncomputable def c2803trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffef003fffc20c0f833fe0ff0b3fc2ccf08f3c2fcf08ffc2
noncomputable def c2803trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3c0fcfc3f3ccfcfc0f3cc3cfc033fc0cf00f3fc3cf
noncomputable def c2803trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c2803trrl c2803trrr
noncomputable def c2803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2803trl c2803trr
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2803t⟩
theorem c2803tlll_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tlll.values = true := by
  decide +kernel
theorem c2803tllr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tllr.values = true := by
  decide +kernel
theorem c2803tll_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2803tlll c2803tllr (by decide +kernel) c2803tlll_closed c2803tllr_closed
theorem c2803tlrl_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tlrl.values = true := by
  decide +kernel
theorem c2803tlrr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tlrr.values = true := by
  decide +kernel
theorem c2803tlr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2803tlrl c2803tlrr (by decide +kernel) c2803tlrl_closed c2803tlrr_closed
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2803tll c2803tlr (by decide +kernel) c2803tll_closed c2803tlr_closed
theorem c2803trll_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803trll.values = true := by
  decide +kernel
theorem c2803trlr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803trlr.values = true := by
  decide +kernel
theorem c2803trl_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2803trll c2803trlr (by decide +kernel) c2803trll_closed c2803trlr_closed
theorem c2803trrl_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803trrl.values = true := by
  decide +kernel
theorem c2803trrr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803trrr.values = true := by
  decide +kernel
theorem c2803trr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c2803trrl c2803trrr (by decide +kernel) c2803trrl_closed c2803trrr_closed
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2803trl c2803trr (by decide +kernel) c2803trl_closed c2803trr_closed
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
