import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3382M : Machine 4 := unpackMachine4 17676957597
noncomputable def c3382tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x46d95fdfbb19b657f7eec46d97edfbb19b65fb7eec01515fdfbb00028007aa0dc96001eb800005627180000000006000005de718000017edde500545fb7eec
noncomputable def c3382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8ddfb763e2a3603d6518002dde740e000b589d03b7258000c1e46e403d7eb59b900f5fad0000f38ca0400044e3281000003d6254002800040e
noncomputable def c3382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3382tll c3382tlr
noncomputable def c3382trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2fefdba32a37dbf6ecc05476efd9f01507ac767c002f6fdba392f00000e0c00076ef383db375fdd9db6cd80f597e01500000e0c0001eb1383
noncomputable def c3382trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19b67efdddf66d87aff77d1b676fdddf66d9dbf777d1b67efdddfdb367afef2d1b900075d72a37fbf6ecf6cdfefdbb32a367afef2d9b900075d7
noncomputable def c3382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3766140001203) c3382trl c3382trr
noncomputable def c3382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3766115595894) c3382tl c3382tr
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x3d7ffbf7b7ed7f7bf6e03d4f58f6efac4f779c0038000), (unpackWindows 10 3 5 0x36cd951b66e48dc99b6236cdc9602a00028000), c3382t⟩
theorem c3382tll_closed : every (GhostNGram.checkLocal c3382M c3382S 2) c3382tll.values = true := by
  decide +kernel
theorem c3382tlr_closed : every (GhostNGram.checkLocal c3382M c3382S 2) c3382tlr.values = true := by
  decide +kernel
theorem c3382tl_closed : every (GhostNGram.checkLocal c3382M c3382S 2) c3382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3382tll c3382tlr (by decide +kernel) c3382tll_closed c3382tlr_closed
theorem c3382trl_closed : every (GhostNGram.checkLocal c3382M c3382S 2) c3382trl.values = true := by
  decide +kernel
theorem c3382trr_closed : every (GhostNGram.checkLocal c3382M c3382S 2) c3382trr.values = true := by
  decide +kernel
theorem c3382tr_closed : every (GhostNGram.checkLocal c3382M c3382S 2) c3382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3766140001203) c3382trl c3382trr (by decide +kernel) c3382trl_closed c3382trr_closed
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 2) c3382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3766115595894) c3382tl c3382tr (by decide +kernel) c3382tl_closed c3382tr_closed
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 18956957377
noncomputable def c3383tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec5603b67a22ba8007b54ac5603b67a2b158007b54000000006000004de7180000a001e683b158007b54
noncomputable def c3383tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x476276cf2b400000f3795456276cf2b40000003281476203b67a2bd880ed9e8ef6203b67a00003ce3281
noncomputable def c3383tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191988615656) c3383tlll c3383tllr
noncomputable def c3383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1500000e0eb1580f6d56ec5603db55abd880f6d2e456203db4b91d880f6d2eef6203db4b8002800040eaf7a76cf317bde9db3cc5457a76cf317bd89db3cad2a2a76cf314a8e9db3cc5477a76cf314002cde740e
noncomputable def c3383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013084921005) c3383tll c3383tlr
noncomputable def c3383trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaf6203b573d15880075cf476203b573ebdeb679ec7457ad9e7b1d1deb679ec7ef7ad9e7b1ca8ab679ec7ec56001eadca8a80f38bf8aea0002a7d75a8000383000079bce0eb158000a9f015079bea7ca8eb679ec7
noncomputable def c3383trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xef7ad9e7bdd1deb679ef7af7ad9e7bdca8eb679ef70150d9e7bdca8ab679ef7457ad9e7bdebde9db38e7457a76ce39d1de9db38e7ec74001db6c0543679ed78af4001db6eb1d00076db2a3a76ce39fbde9db38e7
noncomputable def c3383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112566375887) c3383trl c3383trr
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386525422467) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76cc0799e6f01db379c0038000), (unpackWindows 16 3 5 0xef7b5ef51dea2bd2a3b15d4a8af7b1af628ec5158f62bac5602a00028000), c3383t⟩
theorem c3383tlll_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tlll.values = true := by
  decide +kernel
theorem c3383tllr_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tllr.values = true := by
  decide +kernel
theorem c3383tll_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191988615656) c3383tlll c3383tllr (by decide +kernel) c3383tlll_closed c3383tllr_closed
theorem c3383tlr_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tlr.values = true := by
  decide +kernel
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013084921005) c3383tll c3383tlr (by decide +kernel) c3383tll_closed c3383tlr_closed
theorem c3383trl_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383trl.values = true := by
  decide +kernel
theorem c3383trr_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383trr.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112566375887) c3383trl c3383trr (by decide +kernel) c3383trl_closed c3383trr_closed
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386525422467) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 18956957577
noncomputable def c3384tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac7003df0da38c00f7c36000b379d03800000f3795000a000103915880f7c2e0000000ca063868007bd4c61a001ef5000280079a0000000006000004de7180ac56001ef500003ce3281
noncomputable def c3384tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x238c00076dfc630001db7d15880075cf015079bea7ca8a80f38bfac70001db7eb158000a9f8e1a0002a7f0da800038301500000e0e2ba8000383000079bce0f1868000a9f
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404836338742) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cdf379c0038000), (unpackWindows 11 3 5 0x18c6238c56382a2a8ac7186c70dac5602a00028000), c3384t⟩
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tl.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tr.values = true := by
  decide +kernel
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404836338742) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 21516957217
noncomputable def c3385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ffc0cccce3f383f30ff40f10fc43f000c0cf03fc0c0e
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  decide +kernel
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 22796957217
noncomputable def c3386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7ff10fc4ff10ff40f133c7cf000c0cf00fc3cf1
noncomputable def c3386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc0ff0ffcffffcec0cfccef038cce3f383f3
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3386t⟩
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tl.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tr.values = true := by
  decide +kernel
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 24077437217
noncomputable def c3387tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c6203ce34691880f38d10000000ca0400034e3281000003cda5691a00079e02d28001e78000280079a0000000006000004da71808c68001e78294a00079e0
noncomputable def c3387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29488017a22000b36de88a3188017a22a462005e888b488017a22a52803ce344002800040ea52203ce34405a00f38d12d2803ce344002cda740e
noncomputable def c3387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775376812241) c3387tll c3387tlr
noncomputable def c3387trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa52803ae98805a1e6fa62a528000317805a1e6dc5e2d2803ae98a948800744e8c68000317a918800744e2d2803cf0fa318800744e2d22001d13a91a0000c5e
noncomputable def c3387trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb4c00f37b7a530001d73e9140000b9fa5300002e7c0541e6db9fa5300000e0c0001e6d383a528005e98805400003838d300000e0e3140000b9f
noncomputable def c3387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775778564706) c3387trl c3387trr
noncomputable def c3387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362801710) c3387tl c3387tr
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cdb369c0038000), (unpackWindows 11 3 5 0x14a50b4a52348c6802d29489691a46318c40028000), c3387t⟩
theorem c3387tll_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tll.values = true := by
  decide +kernel
theorem c3387tlr_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tlr.values = true := by
  decide +kernel
theorem c3387tl_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775376812241) c3387tll c3387tlr (by decide +kernel) c3387tll_closed c3387tlr_closed
theorem c3387trl_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387trl.values = true := by
  decide +kernel
theorem c3387trr_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387trr.values = true := by
  decide +kernel
theorem c3387tr_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775778564706) c3387trl c3387trr (by decide +kernel) c3387trl_closed c3387trr_closed
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362801710) c3387tl c3387tr (by decide +kernel) c3387tl_closed c3387tr_closed
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 24077597217
noncomputable def c3388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3ff0333338fce0fccfc20ff4cc203c403033c03f00fc4c0e
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3388t⟩
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388t.values = true := by
  decide +kernel
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 24078077217
noncomputable def c3389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0ff4cc23f080f10fc43f000c0cf03fc033d
noncomputable def c3389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3f3c0ff33f03cf0f33f3b033cccc3f3
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tl.values = true := by
  decide +kernel
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tr.values = true := by
  decide +kernel
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 24078237217
noncomputable def c3390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0ff4cc23f080f100c0cf00fc03f1
noncomputable def c3390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0f33338fcec0cc3f3
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3390t⟩
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tl.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tr.values = true := by
  decide +kernel
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 24078397217
noncomputable def c3391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38cc20ff40c23f08ff003c4cf000c00f00fc03f1
noncomputable def c3391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff0f30fcc3333f3b033cccf3f3
noncomputable def c3391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3391tl c3391tr
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391tl_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tl.values = true := by
  decide +kernel
theorem c3391tr_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tr.values = true := by
  decide +kernel
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3391tl c3391tr (by decide +kernel) c3391tl_closed c3391tr_closed
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 24078877217
noncomputable def c3392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf20fc8ffdf3f43fdfff43f1f0f43f000c0cf003c4cfd
noncomputable def c3392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ff3ffccff03ff0ff0fff0330fcc3ce3038cce3f3b03f
noncomputable def c3392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3392tl c3392tr
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392tl_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tl.values = true := by
  decide +kernel
theorem c3392tr_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tr.values = true := by
  decide +kernel
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3392tl c3392tr (by decide +kernel) c3392tl_closed c3392tr_closed
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 24079037217
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e3fcbff2f3cbffd33c83f20ff40f10fc7cf000c0cf00fc0ffd
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff0fcffcec0cc3ce333bcce3f3b03f
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 24079197217
noncomputable def c3394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0ff4cf23fc80f100c0cf00fc03f1
noncomputable def c3394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f3f3b0330fcfc3f
noncomputable def c3394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3394tl c3394tr
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3394t⟩
theorem c3394tl_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tl.values = true := by
  decide +kernel
theorem c3394tr_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tr.values = true := by
  decide +kernel
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3394tl c3394tr (by decide +kernel) c3394tl_closed c3394tr_closed
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 24079677217
noncomputable def c3395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3ff0333338fce0fccff20ff4cf203c403033c03f00fc4c0e
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3395t⟩
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  decide +kernel
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 24079837217
noncomputable def c3396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cf20fc8ff203c43f100c0cf00fc03fd
noncomputable def c3396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f30f38fcec0cf03f
noncomputable def c3396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3396tl c3396tr
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396tl_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tl.values = true := by
  decide +kernel
theorem c3396tr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tr.values = true := by
  decide +kernel
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3396tl c3396tr (by decide +kernel) c3396tl_closed c3396tr_closed
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 24079997217
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20ff4cf20fc80f100c0cf00fc03f1
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fcec0cf03f
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 1165013337
noncomputable def c3398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033ccccc0e3308fc23c380f1cc330cc3cc003030c0330c0300cd
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3398t⟩
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  decide +kernel
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 1165021337
noncomputable def c3399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330334cc2303833100c0c30c0300f1
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3399t⟩
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  decide +kernel
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 1165037337
noncomputable def c3400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c3330cc33000c00c0c303cc300c
noncomputable def c3400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cc333ccccc0e0308cc23f08f0e
noncomputable def c3400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3400tl c3400tr
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3400t⟩
theorem c3400tl_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tl.values = true := by
  decide +kernel
theorem c3400tr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tr.values = true := by
  decide +kernel
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3400tl c3400tr (by decide +kernel) c3400tl_closed c3400tr_closed
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 1165109337
noncomputable def c3401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cc300ccc330f3000c0c300cc300c
noncomputable def c3401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccc0e33083c23f08f0e
noncomputable def c3401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3401tl c3401tr
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3401t⟩
theorem c3401tl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tl.values = true := by
  decide +kernel
theorem c3401tr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tr.values = true := by
  decide +kernel
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3401tl c3401tr (by decide +kernel) c3401tl_closed c3401tr_closed
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 1165117337
noncomputable def c3402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc03c40ccc3303cc3cc300c00c0c300cc330c
noncomputable def c3402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf333c3cc3f33038f0e33083c23f0b033
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3402t⟩
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tl.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tr.values = true := by
  decide +kernel
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 8844965397
noncomputable def c3403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b03330cccc200c300c03c4c0e
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  decide +kernel
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 1165013437
noncomputable def c3404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc303c33c3cf03fc33303cc3c3000c0c300cc3f30
noncomputable def c3404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f33fc3cf3f3cf0f033cccf30fc
noncomputable def c3404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3404tll c3404tlr
noncomputable def c3404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdc3c4cf1f3c4ccd
noncomputable def c3404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfcff0ec0cf333303bc0ef308fc2ff08f0e
noncomputable def c3404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3404trl c3404trr
noncomputable def c3404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3404tl c3404tr
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3404t⟩
theorem c3404tll_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tll.values = true := by
  decide +kernel
theorem c3404tlr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tlr.values = true := by
  decide +kernel
theorem c3404tl_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3404tll c3404tlr (by decide +kernel) c3404tll_closed c3404tlr_closed
theorem c3404trl_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404trl.values = true := by
  decide +kernel
theorem c3404trr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404trr.values = true := by
  decide +kernel
theorem c3404tr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3404trl c3404trr (by decide +kernel) c3404trl_closed c3404trr_closed
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3404tl c3404tr (by decide +kernel) c3404tl_closed c3404tr_closed
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 1165021437
noncomputable def c3405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f308c0ec3370f10334cc2fcc73313cc703c00c0c300cc40f1
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3405t⟩
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  decide +kernel
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 8844965497
noncomputable def c3406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f03330cc0ce303bc0ec338cc233c7cf103c4030c0c303cc3c7cc2
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3406t⟩
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  decide +kernel
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 1164981537
noncomputable def c3407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100340f1c3c4cf1f3c303c00c303033c0031
noncomputable def c3407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cccc2f308c0e3f37fcdc3343cdcf34c02
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3407t⟩
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tl.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tr.values = true := by
  decide +kernel
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 1165013537
noncomputable def c3408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccf30fccff0ff000c033033c303c
noncomputable def c3408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e3308fc2303b033
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3408t⟩
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tl.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tr.values = true := by
  decide +kernel
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 1165021537
noncomputable def c3409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cccc203c43cd3f0b0fccff0ff000c0cf0c0f0331
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3409t⟩
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  decide +kernel
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 1165061537
noncomputable def c3410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f133c7cf1f3c303c00c303033c3c31
noncomputable def c3410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcc2303bc0efff7c02f3f43fd3ff4cc2
noncomputable def c3410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3410tl c3410tr
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3410t⟩
theorem c3410tl_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tl.values = true := by
  decide +kernel
theorem c3410tr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tr.values = true := by
  decide +kernel
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3410tl c3410tr (by decide +kernel) c3410tl_closed c3410tr_closed
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 8844965597
noncomputable def c3411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f13308fc2ccf30fc00c0330c0f33fc
noncomputable def c3411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfccff3033f0f30f3b033cccccf3
noncomputable def c3411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3411tl c3411tr
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3411t⟩
theorem c3411tl_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tl.values = true := by
  decide +kernel
theorem c3411tr_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tr.values = true := by
  decide +kernel
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3411tl c3411tr (by decide +kernel) c3411tl_closed c3411tr_closed
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 15244965597
noncomputable def c3412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cec0cccf303c4cc200c303c30f0c0e
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3412t⟩
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  decide +kernel
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 1165173217
noncomputable def c3413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033ccccc0e3308fc23c380cdc03730d3cc003030c033003c70cd
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3413t⟩
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  decide +kernel
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 8845197217
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b03330cccc200c00f1c034c0e
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 15245197217
noncomputable def c3415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc20f373cd033430dcc370cd0034ff003c4f3000c0c3033c300d
noncomputable def c3415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fc3cf3333ccf3f330cc033c0ccf0e3f08c0e0338333
noncomputable def c3415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3415tl c3415tr
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415tl_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tl.values = true := by
  decide +kernel
theorem c3415tr_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tr.values = true := by
  decide +kernel
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3415tl c3415tr (by decide +kernel) c3415tl_closed c3415tr_closed
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 21645197217
noncomputable def c3416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0343f10034ff000c00f033c00f1
noncomputable def c3416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cc23f0b3cdcc370cd0f340c2
noncomputable def c3416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3416tll c3416tlr
noncomputable def c3416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccc330ccc0330338cce3f3b033
noncomputable def c3416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff03fc3cf3f300fc33f
noncomputable def c3416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3416trl c3416trr
noncomputable def c3416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3416tl c3416tr
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416tll_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tll.values = true := by
  decide +kernel
theorem c3416tlr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tlr.values = true := by
  decide +kernel
theorem c3416tl_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3416tll c3416tlr (by decide +kernel) c3416tll_closed c3416tlr_closed
theorem c3416trl_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416trl.values = true := by
  decide +kernel
theorem c3416trr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416trr.values = true := by
  decide +kernel
theorem c3416tr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3416trl c3416trr (by decide +kernel) c3416trl_closed c3416trr_closed
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3416tl c3416tr (by decide +kernel) c3416tl_closed c3416tr_closed
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 8845237217
noncomputable def c3417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f03330cc0ce303bc0ec338cc2f3c703dc3c4030c0c00f133c7cc2
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3417t⟩
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  decide +kernel
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 3725253217
noncomputable def c3418tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b823dbb101700003694002ed7dbb10001578ca06ec900002810000000ca040000375795314c0000a06f760011ec8000a006eb80056036bec8000000006000006eaf1802dd80047b224530000281
noncomputable def c3418tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7600009472dd8006e4bc056037593fbdee00459d805b836b6762dee00459d80560000483000bbabd8399228000302000a000183aec900008edbdee08f6ec4ac9001b5d5298a0000c080028009c32
noncomputable def c3418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789068372913) c3418tl c3418tr
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xd83750023babc1b58000), (unpackWindows 13 3 5 0x5ef72dee02deec95eec2dd802b245318a6648a53140028000), c3418t⟩
theorem c3418tl_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418tl.values = true := by
  decide +kernel
theorem c3418tr_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418tr.values = true := by
  decide +kernel
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789068372913) c3418tl c3418tr (by decide +kernel) c3418tl_closed c3418tr_closed
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 5005253217
noncomputable def c3419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x590000aa50000000ca0400045a328100000ac5a54c53000028100000000600000562d180000a00563214e30000281
noncomputable def c3419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14e500007572a9c0055518055000048301540ac5cdc002d62d50e718a0000c09ca70000302000a0001438002800992a
noncomputable def c3419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 713635660546) c3419tl c3419tr
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a0ac6b168000), (unpackWindows 10 3 5 0x1ca7154e539402a94e318a6718a53140028000), c3419t⟩
theorem c3419tl_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419tl.values = true := by
  decide +kernel
theorem c3419tr_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419tr.values = true := by
  decide +kernel
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 713635660546) c3419tl c3419tr (by decide +kernel) c3419tl_closed c3419tr_closed
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 6285253217
noncomputable def c3420tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc5a550e500178e80000000ca0400045a32819cd0005e3a333400178e8000000006000005e2d180000a005e341d9400178e8
noncomputable def c3420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800040e76660bc66850ec82f19a12a1c0bc72a673982f19a19a340002e7728d0000b9d72b40002e7733982f19a1
noncomputable def c3420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24159194013) c3420tll c3420tlr
noncomputable def c3420trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ec80174469ce6005d11b33980174467666005d119d940007d3a000a001e88a7340007d3accd0001f4e90e50007d3a
noncomputable def c3420trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10e5000075f9cd00001d7f334000075f76500001d7c05402f17379a1c0000e0f2870000383729c0000e0ca870017547
noncomputable def c3420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579203) c3420trl c3420trr
noncomputable def c3420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769840142) c3420tl c3420tr
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2e0bc6f168000), (unpackWindows 12 3 5 0x43b2eccf339ce732a1c8729d9466689cd002a00028000), c3420t⟩
theorem c3420tll_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tll.values = true := by
  decide +kernel
theorem c3420tlr_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tlr.values = true := by
  decide +kernel
theorem c3420tl_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24159194013) c3420tll c3420tlr (by decide +kernel) c3420tll_closed c3420tlr_closed
theorem c3420trl_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420trl.values = true := by
  decide +kernel
theorem c3420trr_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420trr.values = true := by
  decide +kernel
theorem c3420tr_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579203) c3420trl c3420trr (by decide +kernel) c3420trl_closed c3420trr_closed
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769840142) c3420tl c3420tr (by decide +kernel) c3420tl_closed c3420tr_closed
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 8845253217
noncomputable def c3421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f703dccf70fd03c43f03fc0f3000c0c3033c03f1
noncomputable def c3421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc3cf3f3cc3cfcec0ccf0e3f08c0e333b333
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3421t⟩
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tl.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tr.values = true := by
  decide +kernel
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 11405253217
noncomputable def c3422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f1cffc0c031003c40ff0000c030f0cc3c03ff0
noncomputable def c3422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0080ffd33ff403fd03fc4cff1300f4c3fd
noncomputable def c3422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c3422tll c3422tlr
noncomputable def c3422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cecc308300ecc03b3f020cc0b33020fc0830c2
noncomputable def c3422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc0cf30f3cc033ccf383fcecff38c00f
noncomputable def c3422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3422trl c3422trr
noncomputable def c3422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3422tl c3422tr
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3422t⟩
theorem c3422tll_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422tll.values = true := by
  decide +kernel
theorem c3422tlr_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422tlr.values = true := by
  decide +kernel
theorem c3422tl_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c3422tll c3422tlr (by decide +kernel) c3422tll_closed c3422tlr_closed
theorem c3422trl_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422trl.values = true := by
  decide +kernel
theorem c3422trr_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422trr.values = true := by
  decide +kernel
theorem c3422tr_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3422trl c3422trr (by decide +kernel) c3422trl_closed c3422trr_closed
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3422tl c3422tr (by decide +kernel) c3422tl_closed c3422tr_closed
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 12685253217
noncomputable def c3423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f10fc43f000c00f033c0ff0
noncomputable def c3423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f080c233083fd0cf733dc3f73fd
noncomputable def c3423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3423tll c3423tlr
noncomputable def c3423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf03330ccfce3c380ce3338033
noncomputable def c3423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00fc3cf3f3003c30f
noncomputable def c3423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3423trl c3423trr
noncomputable def c3423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3423tl c3423tr
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423tll_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tll.values = true := by
  decide +kernel
theorem c3423tlr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tlr.values = true := by
  decide +kernel
theorem c3423tl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3423tll c3423tlr (by decide +kernel) c3423tll_closed c3423tlr_closed
theorem c3423trl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423trl.values = true := by
  decide +kernel
theorem c3423trr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423trr.values = true := by
  decide +kernel
theorem c3423tr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3423trl c3423trr (by decide +kernel) c3423trl_closed c3423trr_closed
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3423tl c3423tr (by decide +kernel) c3423tl_closed c3423tr_closed
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 17805253217
noncomputable def c3424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd00ff40ff1300f4c3fd300c43ff0cffc330f0000c030f003fc000f1
noncomputable def c3424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300ff3fce300ccc0ffccf3b30ce0cf38300e0c30b30c2cc0383fce
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3424t⟩
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424tl.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424tr.values = true := by
  decide +kernel
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 19085253217
noncomputable def c3425tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43d6001f0f9ebc0007c5e000a0001038002d62d40e000a001e48800045a328100000ac5a5400280158c800000000600000562d1800000000ca040590000a9d
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8780155c743d60001f5d78c0000b9fc6300002e7c05402b17b75e2e0000e0f18b8000383c630001f17805400003837ade0000e0debc0000b9f
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1618128960606) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a0ac6b168000), (unpackWindows 8 3 5 0xc630bc61ebc150f43d602a00028000), c3425t⟩
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425tl.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1618128960606) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 21645253217
noncomputable def c3426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec0cc3fd0fc703d3fc003033c03f003c4cc2
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  decide +kernel
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 24205253217
noncomputable def c3427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c3427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3fccce3308fc23038fce
noncomputable def c3427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3427tl c3427tr
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3427t⟩
theorem c3427tl_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tl.values = true := by
  decide +kernel
theorem c3427tr_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tr.values = true := by
  decide +kernel
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3427tl c3427tr (by decide +kernel) c3427tl_closed c3427tr_closed
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 25485253217
noncomputable def c3428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c230380fd0ff4cc203c43f100c0cf00fc303d
noncomputable def c3428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f30f38fcec0ccff3
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3428t⟩
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tl.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tr.values = true := by
  decide +kernel
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 8845277217
noncomputable def c3429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b3fd3308fc2c0f733d00c033003c70fd
noncomputable def c3429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfccff3033f0f30f3b033cccccf3
noncomputable def c3429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3429tl c3429tr
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3429t⟩
theorem c3429tl_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tl.values = true := by
  decide +kernel
theorem c3429tr_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tr.values = true := by
  decide +kernel
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3429tl c3429tr (by decide +kernel) c3429tl_closed c3429tr_closed
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 21645277217
noncomputable def c3430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f0b03d03f43fd3fc00f100c0cf00fc03f1
noncomputable def c3430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffc0cccf333383ce3f383f3
noncomputable def c3430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3430tl c3430tr
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3430t⟩
theorem c3430tl_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430tl.values = true := by
  decide +kernel
theorem c3430tr_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430tr.values = true := by
  decide +kernel
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3430tl c3430tr (by decide +kernel) c3430tl_closed c3430tr_closed
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 8845493217
noncomputable def c3431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00fcc3f3333c3b033c3ccfc20334cc23cc003030c033003c4c0e
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3431t⟩
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  decide +kernel
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 8845517217
noncomputable def c3432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0308cc23f080f100c0c303cc00cd
noncomputable def c3432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03c30fcc3f0f3c0cc333cccc00f
noncomputable def c3432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3432tl c3432tr
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3432t⟩
theorem c3432tl_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tl.values = true := by
  decide +kernel
theorem c3432tr_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tr.values = true := by
  decide +kernel
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3432tl c3432tr (by decide +kernel) c3432tl_closed c3432tr_closed
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 8845573217
noncomputable def c3433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fd3308fc20fc00f100c0c303cc03f1
noncomputable def c3433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3433tl c3433tr
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433tl_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tl.values = true := by
  decide +kernel
theorem c3433tr_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tr.values = true := by
  decide +kernel
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3433tl c3433tr (by decide +kernel) c3433tl_closed c3433tr_closed
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 8845597217
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c38cc20f08fc23cc00f100c0c300cc00fd
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00fcccf0f30fcf30f
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 15245501217
noncomputable def c3435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303b03333080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3435t⟩
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  decide +kernel
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 15245517217
noncomputable def c3436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd003c4c0cd00f3433f0000c330300c3c03ff0
noncomputable def c3436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cccc03f00cfcc03303308300e033383333
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c3436t⟩
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tl.values = true := by
  decide +kernel
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tr.values = true := by
  decide +kernel
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 15245581217
noncomputable def c3437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c3437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0ccc0ec3f4cc2f308cce
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3437t⟩
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tl.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tr.values = true := by
  decide +kernel
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 21645493217
noncomputable def c3438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0f34cc23f08ff000c033033c00f1
noncomputable def c3438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f3c0cf333c3cf03f
noncomputable def c3438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3438tl c3438tr
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3438t⟩
theorem c3438tl_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tl.values = true := by
  decide +kernel
theorem c3438tr_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tr.values = true := by
  decide +kernel
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3438tl c3438tr (by decide +kernel) c3438tl_closed c3438tr_closed
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 21645517217
noncomputable def c3439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0308cc23f080f10fc4cf000c00f03fc03cd
noncomputable def c3439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff0f3cfcc3333f3b033cccc03f
noncomputable def c3439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3439tl c3439tr
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3439t⟩
theorem c3439tl_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tl.values = true := by
  decide +kernel
theorem c3439tr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tr.values = true := by
  decide +kernel
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3439tl c3439tr (by decide +kernel) c3439tl_closed c3439tr_closed
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 21645573217
noncomputable def c3440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b0330ff40f10fc43f000c0cf03fc0cc2
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  decide +kernel
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 21645597217
noncomputable def c3441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc43fd3308ff000c0cf00fc00f1
noncomputable def c3441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f33338fcec0cf03f
noncomputable def c3441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3441tl c3441tr
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3441t⟩
theorem c3441tl_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tl.values = true := by
  decide +kernel
theorem c3441tr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tr.values = true := by
  decide +kernel
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3441tl c3441tr (by decide +kernel) c3441tl_closed c3441tr_closed
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 2445765237
noncomputable def c3442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc0ecfc4cc233380f1c3c430c00c00f0cc303f1
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3442t⟩
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  decide +kernel
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 3725765237
noncomputable def c3443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c730c00c700c00c00f0003030c
noncomputable def c3443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccec0cccc20fc73f13008c0e
noncomputable def c3443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3443tl c3443tr
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3443t⟩
theorem c3443tl_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tl.values = true := by
  decide +kernel
theorem c3443tr_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tr.values = true := by
  decide +kernel
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3443tl c3443tr (by decide +kernel) c3443tl_closed c3443tr_closed
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 5005765237
noncomputable def c3444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1fc300f1c3c430ccc300f000c3030c3c0f0c
noncomputable def c3444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef338cc2f30bff1cfc4ff10008c0e
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3444t⟩
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tl.values = true := by
  decide +kernel
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tr.values = true := by
  decide +kernel
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 10125765237
noncomputable def c3445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4c313c33f0cf0c4c0cf0300f000c3030c3c030c
noncomputable def c3445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef338cc2f30bff10fc4ff1f008c0e
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3445t⟩
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tl.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tr.values = true := by
  decide +kernel
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 11405765237
noncomputable def c3446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00f3308c0e33380f10fc400c00c00f00c30c02
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3446t⟩
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  decide +kernel
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 12685765237
noncomputable def c3447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338cce3038cc23f08f0e0fc430c03c40f000c03300fc00c2
noncomputable def c3447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3447t⟩
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tl.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tr.values = true := by
  decide +kernel
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 16525765237
noncomputable def c3448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf130c4f0cfc300f10c30c0cf0300f000c3030c3c330c
noncomputable def c3448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fccce303bc0ef33bc023308ff10fc73f1ffc7cc2
noncomputable def c3448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3448tl c3448tr
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3448t⟩
theorem c3448tl_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tl.values = true := by
  decide +kernel
theorem c3448tr_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tr.values = true := by
  decide +kernel
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3448tl c3448tr (by decide +kernel) c3448tl_closed c3448tr_closed
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 17805765237
noncomputable def c3449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccec0cccc2cfc4c02303b0f1cc300f1c03003003c000c0c303f1
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3449t⟩
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  decide +kernel
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 19085765237
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc730c00c00f00c300f1
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccce30380cec33b033
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 22925765237
noncomputable def c3451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf10c30f0c00c00f0c3c3f0c
noncomputable def c3451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0ccc0effc4cc2f30bc0e
noncomputable def c3451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3451tl c3451tr
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3451t⟩
theorem c3451tl_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tl.values = true := by
  decide +kernel
theorem c3451tr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tr.values = true := by
  decide +kernel
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3451tl c3451tr (by decide +kernel) c3451tl_closed c3451tr_closed
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 24205765237
noncomputable def c3452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc0e333b03303c43f100c00f00c30cc2
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3452t⟩
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  decide +kernel
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 25485765237
noncomputable def c3453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383ce30383c23f08f0e0fc430c03c40f000c03300fc0cc2
noncomputable def c3453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3453t⟩
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tl.values = true := by
  decide +kernel
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tr.values = true := by
  decide +kernel
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 1165765257
noncomputable def c3454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b03303c40300c30cc2
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  decide +kernel
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 1165765277
noncomputable def c3455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b3330f080c2330830c00c033003c4fc2
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3455t⟩
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  decide +kernel
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 1165765297
noncomputable def c3456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3cc3f3ccccf0ec0cc0f33f08cc20f0830c00c033003c4c0e
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  decide +kernel
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 1165765337
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf3333308fc200c030c03c4c0e
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 1165765357
noncomputable def c3458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38fc2303b0333c080f1300830c00c000c00c4cc2
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3458t⟩
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  decide +kernel
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 1165765377
noncomputable def c3459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccccc23f080f100c030c0008c0e
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3459t⟩
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  decide +kernel
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 1165765397
noncomputable def c3460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccf0e00cf3333f080c2330830c00c033003c4c0e
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3460t⟩
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  decide +kernel
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 1165773437
noncomputable def c3461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c3c0cf333c33c003c00c0c30f0c303c
noncomputable def c3461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf34cc23038ccdc3c40cdc3343cd
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3461t⟩
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tl.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tr.values = true := by
  decide +kernel
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 1165781437
noncomputable def c3462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b03330080cd0f34cc203c433c00c4cf000c0c3000f000d
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3462t⟩
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  decide +kernel
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 1165813437
noncomputable def c3463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38fc2303b0330f3433c03c4cf000c03303fc0cc2
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3463t⟩
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  decide +kernel
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 1165821437
noncomputable def c3464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3cd3308fc20cf033100c0cf03fc00f1
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3464t⟩
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  decide +kernel
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 1165829437
noncomputable def c3465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38fc2303b0330c080f10f34ff000c0cf00cf0cc2
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3465t⟩
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  decide +kernel
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 1165837437
noncomputable def c3466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080f10f34ff000c033033c033c
noncomputable def c3466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cf0333f08c0e3c38333
noncomputable def c3466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3466tl c3466tr
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3466t⟩
theorem c3466tl_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tl.values = true := by
  decide +kernel
theorem c3466tr_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tr.values = true := by
  decide +kernel
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3466tl c3466tr (by decide +kernel) c3466tl_closed c3466tr_closed
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 1165853437
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0f3cfcf0cfcf3c3c3c00c3c3033c033c
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033330bcc23038ffd33f7cfd0ff7ffd
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 1165861437
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c433c3cf3f3cf3c0c3c00c3c3033c3c3c
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccc2f308c0e3ff7ffd33f7cfd0ff7c02
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 1165909437
noncomputable def c3469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e3f08c0ec0cccc203c43fd3fc00300cc0cf00cf03c2
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3469t⟩
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  decide +kernel
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 1165917437
noncomputable def c3470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080f10ff4ff000c033033c033c
noncomputable def c3470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf0333f08c0e3c3b333
noncomputable def c3470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3470tl c3470tr
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470tl_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tl.values = true := by
  decide +kernel
theorem c3470tr_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tr.values = true := by
  decide +kernel
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3470tl c3470tr (by decide +kernel) c3470tl_closed c3470tr_closed
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 1165765457
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b033330bcc230380f133c4f3c00c033cfcf3cf1
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 1165765477
noncomputable def c3472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b03303c40300cf0cc2
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3472t⟩
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  decide +kernel
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 2445765497
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033cc330f3b03333cccc2303833c00c003c03c40ce
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 5005765497
noncomputable def c3474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce0c38f0e00383c23f08c0e03080020c0833c00c033003c4cc2
noncomputable def c3474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003f3f33fcc30f33cc0f3c3cc33300cf033cccc3f3
noncomputable def c3474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3474tl c3474tr
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474tl_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tl.values = true := by
  decide +kernel
theorem c3474tr_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tr.values = true := by
  decide +kernel
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3474tl c3474tr (by decide +kernel) c3474tl_closed c3474tr_closed
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 6285765497
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf380333f08c0e3c380c2330833c00c033003c43c2
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3fcc00f0c3ccf30fcc0f30ccf333c3cf3f3
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 8845765497
noncomputable def c3476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38fc230380f100c03300cf0cc2
noncomputable def c3476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033ccf3c0cf333c3cf3f3
noncomputable def c3476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3476tl c3476tr
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3476t⟩
theorem c3476tl_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476tl.values = true := by
  decide +kernel
theorem c3476tr_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476tr.values = true := by
  decide +kernel
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3476tl c3476tr (by decide +kernel) c3476tl_closed c3476tr_closed
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 10125765497
noncomputable def c3477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3cec0cccf303c4cc200c033c0cc4c0e
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  decide +kernel
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 11405765497
noncomputable def c3478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38fc2303830200c033c03c4cc2
noncomputable def c3478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033ccf3c0cf333c3cf3f3
noncomputable def c3478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3478tl c3478tr
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478tl_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tl.values = true := by
  decide +kernel
theorem c3478tr_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tr.values = true := by
  decide +kernel
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3478tl c3478tr (by decide +kernel) c3478tl_closed c3478tr_closed
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 12685765497
noncomputable def c3479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e3308fc230380f100c03300cf00c2
noncomputable def c3479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfccff3033f0f3c0cc333cccccf3
noncomputable def c3479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3479tl c3479tr
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3479t⟩
theorem c3479tl_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tl.values = true := by
  decide +kernel
theorem c3479tr_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tr.values = true := by
  decide +kernel
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3479tl c3479tr (by decide +kernel) c3479tl_closed c3479tr_closed
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 17805765497
noncomputable def c3480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3b03333cccc200c033c03c4c0e
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3480t⟩
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  decide +kernel
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 19085765497
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0e033b0ce03c70f100c033cccf0cc2
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00ff03f30ffc33cf3b03330cccf3
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 22925765497
noncomputable def c3482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc20fc4ff1ffc40f133c4f3c00c033cfcf3cf1
noncomputable def c3482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff33cfcf3c0fcfceff3bccef038cce0f3b033
noncomputable def c3482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3482tl c3482tr
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3482t⟩
theorem c3482tl_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tl.values = true := by
  decide +kernel
theorem c3482tr_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tr.values = true := by
  decide +kernel
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3482tl c3482tr (by decide +kernel) c3482tl_closed c3482tr_closed
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 24205765497
noncomputable def c3483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0f08fc230380f100c03300cf0cc2
noncomputable def c3483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fccf3c0cf333c3cf3f3
noncomputable def c3483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3483tl c3483tr
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483tl_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tl.values = true := by
  decide +kernel
theorem c3483tr_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tr.values = true := by
  decide +kernel
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3483tl c3483tr (by decide +kernel) c3483tl_closed c3483tr_closed
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 25485765497
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0f08fc230380f100c03300cf0cc2
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcfccff303fccf3c0cf333c3cc3f3
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 3725765537
noncomputable def c3485tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c6326de286318c9b78a1000b26de28400000032810001268ca04058c9b78a12a1403c9af0b141e4dba88c507936ea000000f2694000000006000001e4d18001507936ea228500f26bc
noncomputable def c3485tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c5003c94de31400f253753e80000e0e3189e4d45e01500000e0c05400f2537016279351780028007922429e001e5480029e4d40e8a14001df24002800040e429e0002878b189e4d45e
noncomputable def c3485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722896713673) c3485tl c3485tr
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e479340038000), (unpackWindows 11 3 5 0x118c4b1880b1429f1428a8546282c5002a00028000), c3485t⟩
theorem c3485tl_closed : every (GhostNGram.checkLocal c3485M c3485S 2) c3485tl.values = true := by
  decide +kernel
theorem c3485tr_closed : every (GhostNGram.checkLocal c3485M c3485S 2) c3485tr.values = true := by
  decide +kernel
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 2) c3485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722896713673) c3485tl c3485tr (by decide +kernel) c3485tl_closed c3485tr_closed
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 5005765537
noncomputable def c3486tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040003de3281000a79d9f500541e76cb0015139db2c0002ce767d4015079c32c000000f6794015003c32c00001ecf1800000000060000059ef18000013b3de500544e70cb0
noncomputable def c3486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a1879ceca8a864e73b2a016b39cec8805a80f3b22016a79cec88a8600f3b2a000b3b3d038002d9ef40e000a7b3d038002ced9aa1000a7866a84002ce19aa1000a00010380028007b22
noncomputable def c3486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94253697) c3486tll c3486tlr
noncomputable def c3486trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1507b3d8fc0544ecf63f016b39d919805ace70466016a79d91980540000383016a03c1198a861e7385a2a1939ce168a86000785a2a1879d94f8a864e7653e2a1803ce16805a9e70466
noncomputable def c3486trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb544e739db431539ce76cb541e739db2d5003ce76d0c500f39db431479ce76cb541e739c32d5139ce70cb5400079c3015079d98fc0544e7663f2d5003ce70d0c500079db
noncomputable def c3486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549587519) c3486trl c3486trr
noncomputable def c3486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723166127422) c3486tl c3486tr
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x273b1e7601ed39ccf3980f39ce079c00784ecf3d9f67bc0038000), (unpackWindows 5 3 5 0xb52a1802a00028000), c3486t⟩
theorem c3486tll_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486tll.values = true := by
  decide +kernel
theorem c3486tlr_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486tlr.values = true := by
  decide +kernel
theorem c3486tl_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94253697) c3486tll c3486tlr (by decide +kernel) c3486tll_closed c3486tlr_closed
theorem c3486trl_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486trl.values = true := by
  decide +kernel
theorem c3486trr_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486trr.values = true := by
  decide +kernel
theorem c3486tr_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549587519) c3486trl c3486trr (by decide +kernel) c3486trl_closed c3486trr_closed
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723166127422) c3486tl c3486tr (by decide +kernel) c3486tl_closed c3486tr_closed
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 10125765537
noncomputable def c3487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc08cc20fc4f3103c7c0203f033c3cf03f000c00f030f0c31
noncomputable def c3487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0f3cfcf30fc0cccce3f38c0e3f0bfc23c3b333
noncomputable def c3487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c3487tl c3487tr
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3487t⟩
theorem c3487tl_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tl.values = true := by
  decide +kernel
theorem c3487tr_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tr.values = true := by
  decide +kernel
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c3487tl c3487tr (by decide +kernel) c3487tl_closed c3487tr_closed
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 11405765537
noncomputable def c3488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc23038c023c08cc20cf00f100c00f000f03f1
noncomputable def c3488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3488tl c3488tr
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3488t⟩
theorem c3488tl_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tl.values = true := by
  decide +kernel
theorem c3488tr_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tr.values = true := by
  decide +kernel
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3488tl c3488tr (by decide +kernel) c3488tl_closed c3488tr_closed
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 12685765537
noncomputable def c3489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338c0e3308fc23c380f10fc40f000c03300cf00c2
noncomputable def c3489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c3489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3489tl c3489tr
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3489t⟩
theorem c3489tl_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tl.values = true := by
  decide +kernel
theorem c3489tr_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tr.values = true := by
  decide +kernel
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3489tl c3489tr (by decide +kernel) c3489tl_closed c3489tr_closed
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 19085765537
noncomputable def c3490tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa4e8001e93a74a0007a4e000a001e08805400efa2e4526001e93800041a3281000a000103800000f0694000000006000001e0d1800000000ca040029e0d40e
noncomputable def c3490tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8a00079bf2a16001df0e74a000099fa528000267c05400f05b7a5260000e0d149800099f01500000e0e93980003839d260000e0e93a000099f
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362801230) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e078340038000), (unpackWindows 8 3 5 0xa5293a5293a1514452602a00028000), c3490t⟩
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 2) c3490tl.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 2) c3490tr.values = true := by
  decide +kernel
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 2) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362801230) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 22925765537
noncomputable def c3491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c3491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc20fc4ff1ffc4cf13ff3ffc03c7cf1
noncomputable def c3491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c3491tll c3491tlr
noncomputable def c3491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcefc38ccef33bc0e3f0bfc23038f0e
noncomputable def c3491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f3c0cf333c3cf03f
noncomputable def c3491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3491trl c3491trr
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3491t⟩
theorem c3491tll_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tll.values = true := by
  decide +kernel
theorem c3491tlr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tlr.values = true := by
  decide +kernel
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c3491tll c3491tlr (by decide +kernel) c3491tll_closed c3491tlr_closed
theorem c3491trl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491trl.values = true := by
  decide +kernel
theorem c3491trr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491trr.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3491trl c3491trr (by decide +kernel) c3491trl_closed c3491trr_closed
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 24205765537
noncomputable def c3492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e3308fc230380f100c00f00cf03f1
noncomputable def c3492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f3b033cccf3f3
noncomputable def c3492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3492tl c3492tr
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3492t⟩
theorem c3492tl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tl.values = true := by
  decide +kernel
theorem c3492tr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tr.values = true := by
  decide +kernel
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3492tl c3492tr (by decide +kernel) c3492tl_closed c3492tr_closed
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 25485765537
noncomputable def c3493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0f38c0e0f08fc23c380f10fc40f000c03300cf0cc2
noncomputable def c3493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c3493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3493tl c3493tr
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3493t⟩
theorem c3493tl_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tl.values = true := by
  decide +kernel
theorem c3493tr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tr.values = true := by
  decide +kernel
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3493tl c3493tr (by decide +kernel) c3493tl_closed c3493tr_closed
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 1165765557
noncomputable def c3494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf3333308fc200c033c03c4c0e
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3494t⟩
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  decide +kernel
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 1165765577
noncomputable def c3495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0ecccc0c2330833c00c033003c4fc2
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3495t⟩
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  decide +kernel
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 1165765597
noncomputable def c3496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3ccccf0ec0cc0f33f08cc20f0833c00c033003c4c0e
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3496t⟩
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  decide +kernel
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 2445933217
noncomputable def c3497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc0ecc34cc233383f1cfc40f100c00f0c3c430d
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3497t⟩
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  decide +kernel
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 3725933217
noncomputable def c3498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x343f1cfc40f100c00f000c70f1
noncomputable def c3498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccec0cccc20c3730d3008c0e
noncomputable def c3498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c3498tl c3498tr
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3498t⟩
theorem c3498tl_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tl.values = true := by
  decide +kernel
theorem c3498tr_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tr.values = true := by
  decide +kernel
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c3498tl c3498tr (by decide +kernel) c3498tl_closed c3498tr_closed
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 16525933217
noncomputable def c3499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc7cf10fc4ff1c3c4c3103c40f000c3030c3c0cf1
noncomputable def c3499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fccce303bc0ef33bc023308f0d0c3730dfc37cc2
noncomputable def c3499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3499tl c3499tr
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3499t⟩
theorem c3499tl_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tl.values = true := by
  decide +kernel
theorem c3499tr_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tr.values = true := by
  decide +kernel
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3499tl c3499tr (by decide +kernel) c3499tl_closed c3499tr_closed
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 1165941217
noncomputable def c3500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b0330c3403003c4cc2
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3500t⟩
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  decide +kernel
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 1165973217
noncomputable def c3501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf3333308fc200c00f10c34c0e
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3501t⟩
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  decide +kernel
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 1165997217
noncomputable def c3502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccf0e00cf3333f080c233080f100c03310c34c0e
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3502t⟩
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  decide +kernel
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 1166013237
noncomputable def c3503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3fdccf43fd33080f1c3c700c00c0cf0333033d
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3503t⟩
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  decide +kernel
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 1166013257
noncomputable def c3504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40f1c3c403d3030ccc00c0c3033c3031
noncomputable def c3504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333008cc230383fdccf40fdc3f73fd
noncomputable def c3504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3504tl c3504tr
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3504t⟩
theorem c3504tl_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tl.values = true := by
  decide +kernel
theorem c3504tr_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tr.values = true := by
  decide +kernel
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3504tl c3504tr (by decide +kernel) c3504tl_closed c3504tr_closed
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 1166013277
noncomputable def c3505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf40f13cc7f31c3c7ccc0cc7cf000c0cf03333331
noncomputable def c3505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cf00e330bcc2303bffd030b3fdfcf43fd3ff70c2
noncomputable def c3505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3505tl c3505tr
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3505t⟩
theorem c3505tl_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tl.values = true := by
  decide +kernel
theorem c3505tr_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tr.values = true := by
  decide +kernel
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3505tl c3505tr (by decide +kernel) c3505tl_closed c3505tr_closed
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 1166013337
noncomputable def c3506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4fcc03c430c00c0cf03fc0ccc
noncomputable def c3506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e3308fc2303b033
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3506t⟩
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tl.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tr.values = true := by
  decide +kernel
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 1166013457
noncomputable def c3507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df0c40f130f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c3507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cfc02330bcc20ff4ffdfcf4cfdf3f7ffd
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3507t⟩
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tl.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tr.values = true := by
  decide +kernel
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 1166013477
noncomputable def c3508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f10cf4cfc00c0cf0f3c3cfc
noncomputable def c3508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cc20ff4ffdfff7cc2
noncomputable def c3508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3508tl c3508tr
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3508t⟩
theorem c3508tl_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tl.values = true := by
  decide +kernel
theorem c3508tr_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tr.values = true := by
  decide +kernel
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3508tl c3508tr (by decide +kernel) c3508tl_closed c3508tr_closed
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 1166021217
noncomputable def c3509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b033330bcc2303833d3cf4cf100c00f1f3c7f3d
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3509t⟩
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  decide +kernel
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
