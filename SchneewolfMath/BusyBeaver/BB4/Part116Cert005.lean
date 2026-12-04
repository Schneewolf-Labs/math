import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c320M : Machine 4 := unpackMachine4 862609397
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380333cc8fcd30c800e0307ff00c33f3000c3c30f3c0ccd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 862609477
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c800ef0cbccd30c8cf20304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 862617377
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3013f300013c33ff03030cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330fc8f3203c800e30c8fcd00c8ccd0c340cd0f34332
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 862625217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00ccf323f34c32003bff00307f3000c3c30f3c0ccd
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 3422633217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00e00ccccd00c3c300304c32
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 5982633217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc0e00cc0f33334c3200c3c30030400e
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 8542633217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f0038c323cc830e3337ff00307f3000c3c30f3c0fcd
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 12382633217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f0038c323cc830e3337ff00307f3000c3c30f3c0fcd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 16222633217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf334cc100c3c300307cc1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc33003b00e00cfc33
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 18782633217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e30cbc320038ccd00c3c300307ccd
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 22622633217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33f0038c323cc830e3337ff00307f3000c3c30f3c0fcd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 25182633217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304ccd3f37cf000c3c30fcc3ff0
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcf0e0038c0e0c38033
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 862705237
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd0c0c800c1f030430fdf0030f0cc000c300303c0c3f0cc
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0033f00cc0f33c003803ce0cfcbf3f20003bc3ce
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 862705257
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000730cc3c333f0cc3c033f00c000c030303c0c030cc
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30320c3f730fdc00c800fdc0304c03df00f700fd
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3833f2ccfcbf3f200fcb03f2cc3c8f0f2fc3cbc3f2
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff33c3ccfcf333fccf0033c0f3bc3ce000cc0f33
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 862705337
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc00e0c383ce3cc8cf233f4ffd30c8ff2
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 862705357
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc0307ff0f033f3000c3c30f3c3f0c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc30e03383ce33c8ff23ff4c323cc800e
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 862705537
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce00ccff233f4c3233c800e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 862705557
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f380333fc8c3233c800e33f7ffc0307c3c00c3c30f3f0ffd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 3422713217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cf33380330fcccfd30c80c100c3c3003f400e
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 5982713217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c3200c3c30030400e
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 8542713217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c380333cc8ffd30c800e0307cf0ffc033000c3c30fcc0cfd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 11102713217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40c13fc3ff003f7f3033c3c3000c0c303cc3cf0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cf3f380330fcc00e0c3833200c8c323cc8cce
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 16222713217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00e00cccfd00c3c300304c32
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 18782713217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc00e30cbc3233f4030f0c00c1f3f4033
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 863425437
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c38c323334fcd3cc80fc30f0f3cf3c0030f0c3f30ffc00c1
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1181009437
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830e0f340c103340c200f0cf03fc033000c0c303cc033c
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1181017437
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000f00c1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1181025437
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff000f033c03c0cf000c0c303cc03f0
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0ce0f38033030800e03343cd0c0830e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 1181033437
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330c3803303080cd0f3400e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1181057437
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c130f703c00c0c3000f3c01
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccc2c0080c2c30bcc2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1181089437
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0cf000c0c303cc03f0
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce00cc00e03f43fd030830e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1181097437
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100f033c0304cf000c0c303cc0ff0
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3ce00cc30e0ff40c200380ce
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 1180961457
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccc2030b0c200380c1c30703c00c003c3007002
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 1180961477
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008f0233040c1c304fc10cf003cc0f333000c3030c3c333c
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf3330cc033c0cc333033830ecc3800ec308cc2c03b0ce
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1180961497
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf330cc3ce00cc3330c380c2003833c00c003c03040ce
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1181209237
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0300f0c3c0cf00cc333000c303030c0f30
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc103070c1cc30f0c3330cc1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380c2c308cc2c3f43fd0cf733d03f73fd
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333c3380330c3b30e033b033
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1181233217
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf330cc3ce00cc3330c380c2003803d00c00c10cf40ce
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 15261489217
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f00cc03f00383cd030830e0304cf03fc033000c0c303cc00cd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 15261497217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 15261513217
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f0c380c200380330334ff00304f3000c0c3033c03cd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 15261569217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00c10f04cf000c0c303cc03f0
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc0ce030800e0c383ce
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 15261577217
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c103f4cf000c0c303cc0ff0
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc3ce003830e0338033
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1182561237
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80c13304fc1c3c0c0c00c3030ccc0f0c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc0cec03830ecc3b0ce
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 1182585257
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c307c0c00c0c303033001
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf200c80f2c3cbcf2
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1182617257
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f01f03300100c0c303030301
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2003803303cb0f203370cd00c8cf2
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 1182625257
noncomputable def c365tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x74514405da7205445145101769c815000074405da7205481e6510000035cc000001c00003a05400745101769c815000001c35da720240000075d769c8090781e1c0000003000000000000000c0192841c00000030000000701769c8092079944000001730
noncomputable def c365tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x781e6400035ca5c4607990000d72970781e6400000ca5c1e07990000002971181e64000000a5c460799000003297001d14575da720541d14515d769c815114514435da720540074510d769c815074514435da720540001d15d769c815114514575da72054
noncomputable def c365tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127832682864724) c365tlll c365tllr
noncomputable def c365tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x781e6400035da454607990000d76914781e6400005da4500781e0000036874000780000001e39460799000017691400000000000c40181e64a000000303607994400035d7680078130000035da000074400035d76881e64a0000001005e64a1000000da1d
noncomputable def c365tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x74518000d769e714514600035da79c400078000d769e711d14600005da79c5145180001769e710074600035da79c607992800000cc5d0001e00005da79c607992800035da4d1e07990035d76915181e6400d75da450001e00000d7693401d180001769e71
noncomputable def c365tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924371176005) c365tlrl c365tlrr
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2190056463349634920) c365tll c365tlr
noncomputable def c365trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1181e6400003112a1e07990000cc44a800000035d769c1e000004000000383a0799280003693121e079900000c44a801e0780000007020000005da7091c0914518035d769e710074600d75da79c474518035d769e717992840000001c08000000000e54702
noncomputable def c365trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1e07800005d96a1d181e00001765a874607835d769c6645181e0035da719801e07835d769c6645181e0d75da7199146078001769c6600781e0035da719801e078001769c661e07990035da44a9181e6400d76912a1d181e0005da719874607800d769c66
noncomputable def c365trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1261542533196091690) c365trll c365trlr
noncomputable def c365trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1145145769c551820000070035da460801d145769c551820000075da7154608000745769c551821d14515da715460874607800d75d96a45181e0035d765a914607800035d96a00781e0000d765a874607800035d96a00781e0035d765a800078000036937a
noncomputable def c365trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x74518175da7157b4514605d769c55ec00078175da7157b1d14600d769c55ed14518035da7157b0074605d769c55ed14518005da7157b0001e00d769c55ec01d18005da7157b00000000000e544c00078005da7157b1d146001769c55ec01d18035da7157b
noncomputable def c365trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 100355475715) c365trrl c365trrr
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1244690593352112490) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 131955848289905) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 6 0x5d769c0d769c01769c0d75da0035da0005da0035d70000d700001700000e000003000000), (unpackWindows 17 4 6 0x4514601d14600074600001e045181e1d181e00781e4607991e07994514511d14510074510001d181e64a000007799284000000), c365t⟩
theorem c365tlll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlll.values = true := by
  decide +kernel
theorem c365tllr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tllr.values = true := by
  decide +kernel
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127832682864724) c365tlll c365tllr (by decide +kernel) c365tlll_closed c365tllr_closed
theorem c365tlrl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlrl.values = true := by
  decide +kernel
theorem c365tlrr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlrr.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924371176005) c365tlrl c365tlrr (by decide +kernel) c365tlrl_closed c365tlrr_closed
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2190056463349634920) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trll.values = true := by
  decide +kernel
theorem c365trlr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trlr.values = true := by
  decide +kernel
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1261542533196091690) c365trll c365trlr (by decide +kernel) c365trll_closed c365trlr_closed
theorem c365trrl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trrl.values = true := by
  decide +kernel
theorem c365trrr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trrr.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 100355475715) c365trrl c365trrr (by decide +kernel) c365trrl_closed c365trrr_closed
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1244690593352112490) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 3) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 131955848289905) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 1182633257
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c30004330cccc30f30ccc030f00c000c030300c033f00c
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cb0032003cb00f2f030400cd0030700c13030700cd
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245761) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf23f3c8ccf2f33c83cf2fc3c80cf20c3cb30f23c3cb0cf2
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccc0333c0cccc333c00ccc0330003b000e000cfc033
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245761) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1182697257
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30007c001ccc30f30cfcc30f00cfc030300c000c03030cc030330c
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cb00f2003f700fdc00cb03c130f07c0c1c0304c0c100f07c3c1
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c8fcf2333cbccf20f3cbf0f2033cb30f2f03c830f23c3cb0cf2
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccfc333f00cc0333c0ccc0033c00cc00ce0003b000ec0338c033
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1182705257
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03070c1c0f4cccf330c0c00c0c30f033001
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccff2ffc800ef3c83f203cb0f233cb3f2
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 1182585277
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc00e00cccf203cb0f2f3cb0cdc3040cdf03003030c0c0c0307032
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 1182609277
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33043c0c003073ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3303c3800330303800f200038030e30cc8c032330c8c3cd03334cccd33f34cf32
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 1182617277
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c1f03030100c0c303033301
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c800e00cf0f2c33703203c8cf2
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 1182625277
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304c0cd0c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c330303800f2000380f0e33cc8cc320ccc83fcd0cf34cfcd300c83f32
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 1182633277
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c800c130334c032cc030330c000c330300c033330c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333000cc03330cccc0cce033c8ccf200038ccce
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1182689277
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf033300c0f0333ff003fc03ff00c03033f0cc3c33cf0cccc00030cc0c33c30cfcc333f0
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c8cffd300c8c3fd303f4ccfd03ff400c1ccf333fcccc333330c0fc333f0ccf3300fc1
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333800ce30338c30e03038cc0e33c38000e30fc8cff2033c8cf32003c8c0f2333c8c00e
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3303ccc3f330cccf3c3300ccf3333cc0cc00330c0cc0fce00f38c3ce33f383c33
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1182697277
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd300c800c10cf0733c1cc030330c000c330300c033330c
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333cccccccce000cc033300038c0ce303c80cf2333c80cce
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1182713277
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330cccc303c0c0c033300ccf03333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f233cc800f2330c8cffd300c8c332333f400c1303f733cccc3333ccccff30c3fd
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfce33338c3ce30338cf0e003380cce33038c00e03038cff2333c8c3f200038c30e
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3ccfcc3ff3cfccc0f330fccc33f30cccf3c3300ccf3033000cc30330f0cf3333
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1182585437
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80c13334fcdf3c0c3c00c3c30fcc0f3c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc0cec03830ecc3b0ce
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1182609437
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c800e0c383cd3cf00c13334fcd
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1182625437
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3803303c8ccd3f3400e3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1182689437
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303c800e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1182697437
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130f0f3c0307cf000c3c30fcc3ff0
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce00cc00e0ff4ffd03c830e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1182705437
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3ce00cc00e3ff40f20c380c130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1182585457
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c307c3c00c0c3030f3c01
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf2c0c80f2c3cbcf2
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1182617457
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f01f0f3c0100c0c3030f0301
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2003803303cb0f203370cdc0c8cf2
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1182689457
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x380033f00c833fd0fff400f2003040ffc3c004f3f0000c330300c0f3c0fd
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1182609477
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf200380f2f337c3233c80c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1182617477
noncomputable def c387tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab665a6c00ea80769b0012b665a6c2a9ad9969b0aa6a000123004a80769b000000000602a9380001803ef20000602a9a80769b0
noncomputable def c387tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc8040ead9964ccaa6b69d93300eada764ccaa6a01d93300ea80764ccaa6b69da6c00eada769b0000e002b712a9ad9964cc
noncomputable def c387tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20093299120) c387tlll c387tllr
noncomputable def c387tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab69d9896a9ad99662503ab6659896a9ada7662500003b32c76a9a8076625000169d9c453548003b1d7552000ec740ea8076625
noncomputable def c387tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d54ceccb557552cb32d5400732ccb554d533b32d540070eccb55000169d9ce53548eccb5575523b32d55354b2ccb55
noncomputable def c387tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939513) c387tlrl c387tlrr
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93938177) c387tll c387tlr
noncomputable def c387trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d533b4ed55d54b2d3b55001ccb4ed540024ed3b55001c3b4ed5400232d3b5500083b4ed553548ed3b5575523b4ed55354b2d3b55
noncomputable def c387trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83b32b6807d8000caa4d52000eb69d548003ada4d520000e080000151382001d3b4ed5407d8003b65000e01d99b4002000050e
noncomputable def c387trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630277461) c387trll c387trlr
noncomputable def c387trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d3b32b680024eccada4d533b32b69d54ceccada4d52cb32b69d54b2ccada75523b32b680070eccada0008cb32b6800732ccada
noncomputable def c387trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8934d533b4eb69d54ced3ada001d3b4eb69d54b2d3ada75523b4eb680070ed3ada4d52cb4eb6800732d3ada
noncomputable def c387trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368401114) c387trrl c387trrr
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368372442) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961675605) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed665803b4ed365a63b4e76632cc1d9800280018000), (unpackWindows 9 3 5 0xfb03ab54d40073aa94d52001c0020000), c387t⟩
theorem c387tlll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlll.values = true := by
  decide +kernel
theorem c387tllr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tllr.values = true := by
  decide +kernel
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20093299120) c387tlll c387tllr (by decide +kernel) c387tlll_closed c387tllr_closed
theorem c387tlrl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlrl.values = true := by
  decide +kernel
theorem c387tlrr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlrr.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939513) c387tlrl c387tlrr (by decide +kernel) c387tlrl_closed c387tlrr_closed
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93938177) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trll.values = true := by
  decide +kernel
theorem c387trlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trlr.values = true := by
  decide +kernel
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630277461) c387trll c387trlr (by decide +kernel) c387trll_closed c387trlr_closed
theorem c387trrl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trrl.values = true := by
  decide +kernel
theorem c387trrr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trrr.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368401114) c387trrl c387trrr (by decide +kernel) c387trrl_closed c387trrr_closed
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368372442) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961675605) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 3742561497
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3338033f0cc0f200c0c3c030400e
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 5022561497
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3338033f0cc0f200c0c3c030400e
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 8862561497
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccfce00cff330c380f20038f3c00c0c3c0304cce
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 16542561497
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc380ce003b00e0c38cc13f04f3c00c0c3c03040f2
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc33f3ccff33f3ccc33f0ccfce333b3ce00cc333
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 17822561497
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f00ccccef33bc33f3c80f233cbc3c00c0c3c030400e
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 21662561497
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3380f2003830e3cf00c100c00f030f03c1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfcf3ffcfc330f38fce00cc333
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 22942561497
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3cfff3f0ccfce00cff330c380f20038f3c00c0c3c0304cce
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 10142561597
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0c100c0c3c0c040f2
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1182729217
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fc13034f0dc3c00c100c3030ccc0cc1
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc0cec03830ecc3b0ce
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1182809337
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00ccc3d33f40f23033c0c00c3c3000300c1
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1182809537
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3330c380ce0f38ffd03c8f3d0f04c3d33f400e
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2462833217
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38f3d03c800e03043c100c00f00fc0c3d
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff33f3cfff300cfc3333383ce3f38333
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 8862833217
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccfce00cff330c380f20038c3d00c00c13cf4cce
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 21662833217
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3380f2003830e0f04c3d00c00f00304f3d
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfcf3ffcfc330f38fce00cc333
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1182849357
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f200380c100c00cc0c04c3d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1182849377
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc03330cf30ec03830e03380f23cf4332330403003300c130f400e
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1182849437
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f20038cfdfff00c130f7cfd
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 2463041217
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038fc103c800ec3c00c100c3030ccc0cc1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0cccf33303c033cc380cec338c33
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 3743041217
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f2303cbc0c1c00c800f20030700c1000c0c001f0004c0c1
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c8ccf2f33c83cf2fc3c80cf20c3cb30f23c3cb0cf2
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303300ccf0033300cfc0330033b00ceff3c8000ec00380033
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30fcc03cf00f30ccfc3330c03ff00f
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 8863041457
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c80cf2300cb33010030400f2cc004cc3c0c004c03c000c0003c030f03301
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0cccf3333cc03c0033cc0cc0cce00038c0ce333380333
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 8863041477
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce03c800e0c38c3200c003c0304f32
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0f0c3fcf300cfc33fccfff3
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 15263057217
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d3033400c1c0307000dfc3c00001000c0f0303c3c30001
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2f03c80032003cb00f2ccf34f3cd0c33730cd0cf37f3cd
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ce000cffcf20003800ce0f3cb3cf2c33c8ccf2f33c8fcf2
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccff303f0ccff333f30ccfc3330c0cc0333c0ccc303f
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 15263065217
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038fcd03c800ef3c00c100c3c30fcc0ccd
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccf3330fc033cc380cec338c33
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 15263097217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83320c34ccd3f37ff00007f3000c3c30f3c00c1
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3ccccf33fcc03330cc0ce003830e0f38333
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 15263105217
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c380f200380333337ff00307f3000c3c30f3c0fcd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 15263113217
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff00304cf000c3c30fcc3cf0
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfc30e3f340f20038033
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116
