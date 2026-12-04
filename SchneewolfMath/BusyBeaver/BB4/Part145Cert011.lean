import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c651M : Machine 4 := unpackMachine4 1066252477
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7cccc330ccc03c7cf030330f000c00f033c00cc
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033300803ec0f8fcdff343cd3fc7ff1cf37002
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1066260477
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ccc00c70f13030cf0f3c00f000c0c30c3c0ccc
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccc02ff37002c0f83cdcf340cdffc400dc334fcd
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1066268477
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1f3300f10fc7cf030330f000c00f033c0ccc
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc0fec0f8c3ec3fb0023008fcd0f373cdff37c02
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1066300477
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe8b8a04000462e2810000000ca04056800954c2b5a04ce34000039ce281000ae8c62e0002c5ce8b8000ae7462e0055000999800000000600002800050c6aae0026660002c6318b8
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa3000048355cc000120daab80003022b5404ce97405500003022b540002e98056a6746a9000b38b9cd400046317150000e745c540003a31715000a04cdaa4056a671735
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73197333) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1334ce318c5d18b9d19c5d17380048000), (unpackWindows 6 3 5 0x1aab80ad2b5402a80028000), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73197333) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1066332477
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f133c3cf000c00f0c3c0c0c
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cf002300b03ecff4ffd3fc7ff10ff7ffd
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1066340477
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7cccf0c70f13030cf0f3c00f000c3c30c3c0ccc
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccc02fff7002c0f83fdcff4cfdffc7c3df3f4ffd
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1066348477
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1f3300f10fc7cf030330f000c00f033c0ccc
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccfec0fbc3ef3fb0023008ffd0ff73fdfff7c02
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1066372477
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13f33fccf3303cccf300f1
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc02c0f8c3efff70020ff73fd3ff4c02
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fec3f8cfef3fb3fe
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 1066380477
noncomputable def c659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330c0c3330cf000c00f0c3c3cf0
noncomputable def c659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4ff1ffc43f1ff300f1c3c73f1
noncomputable def c659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c659tll c659tlr
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfffe00cf3fe33fbcfe3ffbc3ec0f8c3e3008ffdfff7002f00b0fe
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659tll_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tll.values = true := by
  decide +kernel
theorem c659tlr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tlr.values = true := by
  decide +kernel
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c659tll c659tlr (by decide +kernel) c659tll_closed c659tlr_closed
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1069444477
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c330cccf330c0c00c00f0c3c00cc
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300fb03e00cfff10fc73f13fc7002
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1075852477
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e00cffcdc00803e0f373cdcfc4ff1ffc4fcd
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1075860477
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc40313333ccc03c4cf0f3c00f000c0c30c3c0c0c
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f80333f37fcdc00b0cd0f3400d3fc7ff103373cd
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1075868477
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc3333ff03033ccccfc3cf00fc30f000c00f033c0ff0
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ffb3fe03fb002c0fb0fe3f343cdcf34ff10fc73f1ffc7fcd
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1075900477
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccc030c4300c0cfc03ff03c330f0f00f3c0c0f0000c03f300c3c0fcf0
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cfb003303f34c002f00f80ccd00f3433f103cc400f103c3433cd
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1075908477
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f3c0fcf00cfc0f0f0000c0c0f00c3c00cf0
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10cf303fcc003c43ccc0c03030cc3c330fccc
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e03c08c03ef00f80fcd03fc403cd0cf34c002
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf003300fccc3fef3cf8c0fe333f8cffe
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1075932477
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f133c3cf000c00f0c3c0c0c
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffdc00b03e0ff73fdcfc4ff1ffc4ffd
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1075940477
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7c313333ccc03c4cf0f3c00f000c3c30c3c0c0c
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f80333ff7ffdc00bcfd0ff7c3d3fc7ff133f73fd
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 1075948477
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0083fdcfc4ff1ffc73fd
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffefff83fec3f8cfef3fb3fe
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 1075972477
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff333cc3f33ccc3030ccc0f30ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff80fec00b03ec3f8ffd0ff73fd3fc70f10fc73f1ffc7ffd
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 1075980477
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7ccc3030ccc3f33cf03fc30f000c00f033c3ff0
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe00cf03efff7002c3f83fdcff4ff10fc73f1ffc4ffd
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 1079044477
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c4c0c00c00f0c3c3c0c
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0f8ff1f3c43f1cfc7ff1
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 2362244477
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c4c0c00c00f0c3c0ccc
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f03e00cccc23fc7ff1c00bcc2
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 4922244477
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c4c0c00c00f0c3c0ccc
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff30b03e00cf0023fc7ff10008cc2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 6202244477
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c4c0c00c00f0c3c0ccc
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f03e00cccc23fc7ff1c00bcc2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 12602244477
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000800c2003c403f10cfc400cc0c330c0f0000c000f00c030f0cc
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003c30333c0cc000ff00f800333c308003e300fb0033
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 19002244477
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c40ccc3330f000c00f03030ccc
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc0f803330cccc2f3080c2ffc7002c30803e
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 22842244477
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc03c70f13033c0c00c00f0c3c0ccc
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcc2c0f8033ffc70020fc73f13fc4cc2
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 24122244477
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c4c0c00c00f0c3c0ccc
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03e00cccc23fc7ff1c00bcc2
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 25402244477
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0833c203f08c0020cfc40ff13c3083fcc0cf300fcc0c0300030303c00ff03c33000f1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff0ffcfc03f00ffc33f3c00ccf0f303ff8c0fe00ff8c3fe33ff80ff3
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1085444477
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc40fcc0ff3000f10c030f0cc000c0c0f003fc033cc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcf00333c3cc33f330ff80ffef00f8c0fe00ff8cffe
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 3712692477
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000f3030b00cd3000bc0c2ff3c73cf13f3c7ccf1c33c4ccf10f3c400cd
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 3712708477
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203370cd00080f1c3c4c0c00c0c3000c400d
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cf0f3003f3c23f0b0c23c080c20f08033
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 3712716477
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c20330800cdc0334c002000c400f1000c030300c03300f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3f000f00c3f030f00ccf0333333083cc2c00ccc333
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 3712788477
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033f3c2030b0c20f08fc2
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 3712796477
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c203f0800fdc03f4c002000c400f1000c030300c03300f1
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3f000f00f3f03cf00fcf03f333f083fc2c00ccc3f3
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 8832644477
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c0c2f3c7002c3080f1c3c4c0c00c3030f030cf1
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 10112692477
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031cc30f0cfc30331
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c2f3343cd03370cd33373cd
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0f3cf080330ccc3f3
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 12691844477
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f0c0cf000fc00cc30c200338c0333000800f1033c4300c000c003300cc30c0c2
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 15232692477
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcc0c2c0334c002f0308fcf1ff3c43cf1333c7ccf1cf3c400cd
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 15232708477
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0cdc00830203c70f100c0c3030300cd
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ff3f08033c3083c2cf080f3
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 15232788477
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080fdc3f40f100c0c3030330f1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08033
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 16512692477
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f0308ccdc00b0c203c730c30c4c0c00c3c300c330f1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 16512716477
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1f030c3100c3c3030300f1
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfc033c0080c2c30803f
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 16512796477
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff00cc0c2c30803f33f40f1c3c4c0c00c3c3030c7002
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 19091844477
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c70cf1003c4f30cfcc3300f10cc33c3300c0330330000c0033030cc3330c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033c00ff00cef030800cec00cffcf13000b3cf1f33c43cf13f3c4c0c2
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 19127044477
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13333ccc00c0c0cf0300f1
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fe00ccc33c30b03effc700203080fe
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 21635844477
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c4c0c00c00f0c3c0ccc
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00e00cc0c23fc7ff1c00b0c2
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 21642244477
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c4c0c00c00f0c3c0ccc
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30b00e00cf0023fc7ff100080c2
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 21645444477
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c4c0c00c00f0c3c0ccc
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00e00cc0c23fc7ff1c00b0c2
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 21661444477
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f330f3cc0c330f0cc0f330c3f00c0300cf0000c0c0f0333c03c0c
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003bc00e03308ccc230f08cc0230c083ff100fc433f130008c0c2
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cf0c330f33b00330c0cfc0ce0c33bc30ef3038c30e0033bccce
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ff0cffc30fc033fc0cff00f3c33cf03333f0cc03333cccf003f
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 21677444477
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c40ccc3330f000c00f03030ccc
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3fc3f803330cc03ec0f80c2ffc7002c3080fe
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 21687044477
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc03c70f13033c0c00c00f0c3c0ccc
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c2c0f8033ffc70020fc73f13fc40c2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 21693444477
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c203f080ff1003c433f130008f0cc0cf300ff0000c0c0f00c0303fcc
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc3ff30cfcc0ff3c00fccffec00cc33fe303f8c3fe03ff8f0f3
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 25491844477
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc203f3833c230308c3c233f0800f1033c4300c000c00f300fc30c002
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfff303ff03ff30ffc3ff3c00fc33f3303ccc3f333fcf00ff
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 25507844477
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c2003c4c0023030833cc000c0300ccc03333cc
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0cfcf33f3c00ff0033303f80ffe33ff8c0f3
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 2515844477
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c70cf1c0f3000f1c03c4330cccc330330000c003300c03003cc
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcf33f3f33f3c003c0fcfc00ccc0f330008c0c20033833f3
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x330ccc00), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 2531844477
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f0033303cc33f3003c4c002000c0300c00f3000fe
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 3776660477
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3030300f1
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfccff30f3f0f3c00803303cc3f3
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 3776676477
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400d03370cd00c40f100c0c3030330f1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c00f033c3cf0fcf3f300cc0f3c3ccff3
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 3776692477
noncomputable def c710tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1aaa8018574000a9be15d0aa90018ee86aa40063ba0aaa801857401549be3b00ad526f8ec000000000600002800050c00009be3b01ad526f8ec0
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2004df0f4056df1d6a92b5b7c75aa5ad6df1d6a900017c74a0552d0000c252b5a9be15d1ad6a6f85740000000ca04002df1d6a9
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23260530036) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa30000483aaa4000120c05501379622b5404de589ad501379626b540c76b2405500003026aa004df0f4055031dac92b540c76b255550000962
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6aa4002757cad526ef8576b549bbe15caa90009d5f6aaa04ddead5550009bcb01540026e6c00281377ab2aaa04ddeac05526ef857
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40826903) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732293200957) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x26f8003004dc0048000), (unpackWindows 13 3 5 0x35552aaad548aa935ad2b5a02b555535aa2b5402a80028000), c710t⟩
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23260530036) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40826903) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732293200957) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 3776740477
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd30f40f1c3c4c0c00c3c30f0c7c3d
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3fcfff3cf3f0f30fcc033fff700203cf3f3
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 3776756477
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fdc00b0fdc0f40fd0ff40f1c3c4c0c00c0c30c0c403d
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3f3f33fcf0f330cc0f30fccc0f
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 3776788477
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c3083fd03f70fdc0080f1c3c4c0c00c0c3000c403d
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf3fcc00fc33f0f30fcc033cf08fc203cf3f3
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 5075844477
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1aa98018574000a9ae15d0aab0018ee86aac0063ba0aa9801857401549ae3b00ad526b8ec000000000600002800050c00009ae3b01ad526b8ec0
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b540c76764ad6d71d6a96b5b5c75aa4055031d9d900015c74a04002d71d6a92b5a9ae15d1ad6a6b85740000000ca04056d71d6a9
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23260267892) c714tll c714tlr
noncomputable def c714trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa300004839aac000120c0550135b622b5404d6d89ad50135b622aa004d70f9aa80135c3e01540000c0956d0000c26002004d70f95350000b62
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d40026b6dad526af84f2aac002755daab0009d576aa604d5eac05526af84f01540026a6c00281357ab2aa604d5eacad526af84f
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40564759) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1843886414297) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x26b8003004d40048000), (unpackWindows 13 3 5 0x35562aacd54caa9b5ad2b5a02b553535aa2b5402a80028000), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23260267892) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trl.values = true := by
  decide +kernel
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40564759) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1843886414297) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 8896644477
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00c0cc30300c33cc3cf303c030c330f0cc3c030000c0c03000cc00f30
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c4fcf13c3c7f0f1033c7ff0c003c43f0cfcc300f0c3fc3030f1
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3f03cfcfc203f08cfc2c00cc03c230f08c0c23000bc002f030bc3c2
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcf03f3f0fcf0ff3f00cf00f3f000f3cfcff3f30033f03cf
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 10176660477
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c400d3cc4331ccc40f13030ff0ffc0cf000c0c30f3c0031
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f3f3c3cc3f33fcf00200cf3cdc3343cd3f340f3
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 10176692477
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3033ff0f3c0ff00033f30ccc0f30f0c0030c0c0c300cc0cf0
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330df3c430dc3c7f3103c4cf1ccc70310cc7f0ccc30f0c00c4f31
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf080c2c308302000b002cc08fcd0f373cd3337f0d03370cdf337fcd
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf033c00f0c3c3cf3fcc3f3cfcc0f300cc333c3cfff3
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 10176708477
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0cfcc0ff3303cc0f02c00cc03f303f340f31003c43ff0000c033f00c030c002
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 10176740477
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f40f31003c7f03d0ffc0300c000c3f0300cfc3f031
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303f3cc002c00ccc0f30fff4fffd3cff7f3fd03ff7fffd
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3300), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 10176788477
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf303cc0fc2c00cc33f303ff40f31003c43ff0000c033f00c030c002
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 11456644477
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3cff30f3c3f303cf0f3cfccf020c0b302c3c403030300f1c008033
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 15299844477
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00800e03c70f10008ccc0f30c0c00c000c0330fcc
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0fcf3f33fcc03303cc3ce033b0cecf3b0f3
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 15306244477
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0338002c00800e3f300f100c0c0c33330f1
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ff03cf0f30f3b3ce00cc3f3
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 15322244477
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ec33b0023008f023f300f100c0c0c33330f1
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ffc3cccf300cf03303cc3f3
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 15331844477
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff0cfcf0033303cf33f33000b33cc003c7300c000c0300c0cf30c0fe
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 15338244477
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c0c0c3330fcc
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fb0fe33f8c3e300bc02c0fbc3e
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c726tll c726tlr
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3c3cccf3c0ccffefff803303cc3f3
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 15351044477
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc7002f3c70f133c4ff1ff33ccc3f33c0c00c0c0c33300f1
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfff0f30fcc033c3fb3fe03cf3f3
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 15354244477
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0800f13000833cc000c0300ccc03333cc
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03ffc33f3303fb0033303cf33f3
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 15357444477
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec3c7002c0f8fcc00c0c0c33300f1
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfccff30ffccf300cc0f3c3cc3f3
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 16576660477
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c3030330f1
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3f3cfccff300cc0f3cf34fcdc00b0f3
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 16576676477
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300200ccc0d3334fcd30c40f100c3c3030330f1
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff0fcf3f303cf0f333ccff3
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 16576692477
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f370f130c40f13034c0c0c3000c00c3c30c03330c
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc03fcfccff303fc0f3c3cc3c2c0080c200cc3f3
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 16576740477
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfdf0c40f100c3c3030330f1
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffff30fff3ff0fcf3f300cc0f3c3ccff3
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 16576756477
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300200ccffd33f7cfdfff40f1c3c4c0c00c3c30f0c7c3d
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcff3ffcc3f303cf0f3cfcfc3f
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 21699844477
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab004c68d2d4b45b3a34c52c0002892d4b0131a34c52c04c68d0002c5af50c000b36bd4300004daf1800000000060000045af180000a0001432d4b0000a24
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5a80026d1958a0009b46a5a80000c08055262dc3e0154d9b70f800000032810000d78ca0714b4db3a342ab116ce8d2d4b4db3a342ab136ce8d00550000302
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387460106804) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb36cdaaed4b01316d30154002626e96a000989b000a04c5aaed430000483000098b5e5d58a366db4e562898b6d3a96a366db4e2a8c000120c000366d797
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x158a366d9db0154d9b678e96a262d9db562898b676e96a366d9dbb52d36cdb4f14b4db36d3b52d16cdb4f14b45b36d32ab116cdb4caac4db36d3
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387388270291) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2845992737614) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db38b6604c66d7c5af6cda98b40048000), (unpackWindows 8 3 5 0x2ab18a5ad4b2b14a5a802a80028000), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387460106804) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387388270291) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2845992737614) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 21706244477
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aac04c68d8aab4673a36a52800028980550000302a5280000c0ad4a0000a260000000ca04002c5af50c000b36bd4300004daf1800000000060000045af180000a000143000035e3281
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x156a4673a4ea52939ce93a94a4673a4eb52898ce93956a2633a4eb52919ce93a94a0131a4eb52804c693a94a0009a46015498b6cf80554e6db3e55a8002691a94a2633a4e
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733179492918) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d4a01319d355a804c674c002ce736abb528002626c00281316aba52804c674c0004e6d7970154002626e943000048355a939ce938aa30000483000098b5e5e94a000989b
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5546739db015539ce76d56a4e739d3a52939ce74ed4a4e739d32aad39ce74ed4a46739d355a919ce74caab26339d3b52898ce74d56a26339d3a52919ce74caab46739d3
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837402827219) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3112322939470) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2739c6734c6604c66d7c5af9cda98b40048000), (unpackWindows 7 3 5 0x555956a5a94a52802a80028000), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733179492918) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837402827219) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3112322939470) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 21709444477
noncomputable def c737tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc0cf30300c33fc3cff03c330c3f0f0fc3c0f0000c0c0f000fc00ff0
noncomputable def c737tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc4fff13cfc7f3f103fc7ffcc003c43fccfcf300fcc3ff3033f1
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c737tll c737tlr
noncomputable def c737trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3f03cfcfce03f38cfcec00cc03ce30f38c0ce3000bc00ef033bc3ce
noncomputable def c737trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff03fff0fff0ffff00ff00fff003f3cfcff3f3003ff03ff
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c737t⟩
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tll.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlr.values = true := by
  decide +kernel
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trl.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trr.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 21722244477
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc080ff13000833020cf303fcc000c00ff00c03000f1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cfcccff30ffccc0f330f38cfcec00ccc3f3
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 21725444477
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033800f103fc4c0020c03033cc000c003f003fc03fcc
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff303cc33f3033fc333330f38cfcec00cc3f33
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
