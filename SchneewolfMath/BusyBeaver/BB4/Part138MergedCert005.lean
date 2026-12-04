import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c5319M : Machine 4 := unpackMachine4 15295043277
noncomputable def c5319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ff300c1c307ccc00c3c0c3330fcc
noncomputable def c5319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff2ffc83f2ccc8f32fccb3f2
noncomputable def c5319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5319tll c5319tlr
noncomputable def c5319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330cccf3f3ccffec3f83fecffbffe
noncomputable def c5319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c5319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c5319trl c5319trr
noncomputable def c5319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5319tl c5319tr
noncomputable def c5319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5319t⟩
theorem c5319tll_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319tll.values = true := by
  decide +kernel
theorem c5319tlr_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319tlr.values = true := by
  decide +kernel
theorem c5319tl_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5319tll c5319tlr (by decide +kernel) c5319tll_closed c5319tlr_closed
theorem c5319trl_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319trl.values = true := by
  decide +kernel
theorem c5319trr_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319trr.values = true := by
  decide +kernel
theorem c5319tr_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c5319trl c5319trr (by decide +kernel) c5319trl_closed c5319trr_closed
theorem c5319t_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5319tl c5319tr (by decide +kernel) c5319tl_closed c5319tr_closed
noncomputable def c5319 : VerifiedNonhalting4 := ⟨c5319M,
  GhostNGram.check_neverHalts c5319M c5319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5319t_closed)⟩
noncomputable def c5320M : Machine 4 := unpackMachine4 15295043337
noncomputable def c5320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33f0cf333c0c00c000c3030f0c
noncomputable def c5320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fccf30cc83f20ff83f3
noncomputable def c5320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c5320tl c5320tr
noncomputable def c5320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5320t⟩
theorem c5320tl_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320tl.values = true := by
  decide +kernel
theorem c5320tr_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320tr.values = true := by
  decide +kernel
theorem c5320t_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c5320tl c5320tr (by decide +kernel) c5320tl_closed c5320tr_closed
noncomputable def c5320 : VerifiedNonhalting4 := ⟨c5320M,
  GhostNGram.check_neverHalts c5320M c5320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5320t_closed)⟩
noncomputable def c5321M : Machine 4 := unpackMachine4 15295043377
noncomputable def c5321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbfcc03043323c33f0c00c0c0cf033ccc
noncomputable def c5321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff303fccff03cccf330f8f3e0ff83f3
noncomputable def c5321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c5321tl c5321tr
noncomputable def c5321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5321t⟩
theorem c5321tl_closed : every (GhostNGram.checkLocal c5321M c5321S 1) c5321tl.values = true := by
  decide +kernel
theorem c5321tr_closed : every (GhostNGram.checkLocal c5321M c5321S 1) c5321tr.values = true := by
  decide +kernel
theorem c5321t_closed : every (GhostNGram.checkLocal c5321M c5321S 1) c5321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c5321tl c5321tr (by decide +kernel) c5321tl_closed c5321tr_closed
noncomputable def c5321 : VerifiedNonhalting4 := ⟨c5321M,
  GhostNGram.check_neverHalts c5321M c5321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5321t_closed)⟩
noncomputable def c5322M : Machine 4 := unpackMachine4 15295043477
noncomputable def c5322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cfef0c83320fc8ffcfff0cfc00c3c3cf3f00c1
noncomputable def c5322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33cc3f30ffbffef0ccff3
noncomputable def c5322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5322tl c5322tr
noncomputable def c5322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5322t⟩
theorem c5322tl_closed : every (GhostNGram.checkLocal c5322M c5322S 1) c5322tl.values = true := by
  decide +kernel
theorem c5322tr_closed : every (GhostNGram.checkLocal c5322M c5322S 1) c5322tr.values = true := by
  decide +kernel
theorem c5322t_closed : every (GhostNGram.checkLocal c5322M c5322S 1) c5322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5322tl c5322tr (by decide +kernel) c5322tl_closed c5322tr_closed
noncomputable def c5322 : VerifiedNonhalting4 := ⟨c5322M,
  GhostNGram.check_neverHalts c5322M c5322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5322t_closed)⟩
noncomputable def c5323M : Machine 4 := unpackMachine4 15295043537
noncomputable def c5323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c5323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fccf30cc83f20ff83f3
noncomputable def c5323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c5323tl c5323tr
noncomputable def c5323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5323t⟩
theorem c5323tl_closed : every (GhostNGram.checkLocal c5323M c5323S 1) c5323tl.values = true := by
  decide +kernel
theorem c5323tr_closed : every (GhostNGram.checkLocal c5323M c5323S 1) c5323tr.values = true := by
  decide +kernel
theorem c5323t_closed : every (GhostNGram.checkLocal c5323M c5323S 1) c5323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c5323tl c5323tr (by decide +kernel) c5323tl_closed c5323tr_closed
noncomputable def c5323 : VerifiedNonhalting4 := ⟨c5323M,
  GhostNGram.check_neverHalts c5323M c5323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5323t_closed)⟩
noncomputable def c5324M : Machine 4 := unpackMachine4 15295043577
noncomputable def c5324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00c10ccbcfc00c3c3c33f0ffc
noncomputable def c5324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30ff8ffe33ccff3
noncomputable def c5324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5324tl c5324tr
noncomputable def c5324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5324t⟩
theorem c5324tl_closed : every (GhostNGram.checkLocal c5324M c5324S 1) c5324tl.values = true := by
  decide +kernel
theorem c5324tr_closed : every (GhostNGram.checkLocal c5324M c5324S 1) c5324tr.values = true := by
  decide +kernel
theorem c5324t_closed : every (GhostNGram.checkLocal c5324M c5324S 1) c5324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5324tl c5324tr (by decide +kernel) c5324tl_closed c5324tr_closed
noncomputable def c5324 : VerifiedNonhalting4 := ⟨c5324M,
  GhostNGram.check_neverHalts c5324M c5324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5324t_closed)⟩
noncomputable def c5325M : Machine 4 := unpackMachine4 15295043597
noncomputable def c5325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f30ff8cf33fcc0c10ccbcfc00c3c3cfff03f2
noncomputable def c5325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5325t⟩
theorem c5325t_closed : every (GhostNGram.checkLocal c5325M c5325S 1) c5325t.values = true := by
  decide +kernel
noncomputable def c5325 : VerifiedNonhalting4 := ⟨c5325M,
  GhostNGram.check_neverHalts c5325M c5325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5325t_closed)⟩
noncomputable def c5326M : Machine 4 := unpackMachine4 2498267257
noncomputable def c5326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0cc8c3333cc0c100340cc00c000c0004032
noncomputable def c5326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5326t⟩
theorem c5326t_closed : every (GhostNGram.checkLocal c5326M c5326S 1) c5326t.values = true := by
  decide +kernel
noncomputable def c5326 : VerifiedNonhalting4 := ⟨c5326M,
  GhostNGram.check_neverHalts c5326M c5326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5326t_closed)⟩
noncomputable def c5327M : Machine 4 := unpackMachine4 2498347257
noncomputable def c5327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c30403d00cb0cc000700c00c000c03300c1
noncomputable def c5327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3ccf3f3ccc33ccc8f32f0cc0cf
noncomputable def c5327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5327tl c5327tr
noncomputable def c5327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5327t⟩
theorem c5327tl_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327tl.values = true := by
  decide +kernel
theorem c5327tr_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327tr.values = true := by
  decide +kernel
theorem c5327t_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5327tl c5327tr (by decide +kernel) c5327tl_closed c5327tr_closed
noncomputable def c5327 : VerifiedNonhalting4 := ⟨c5327M,
  GhostNGram.check_neverHalts c5327M c5327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5327t_closed)⟩
noncomputable def c5328M : Machine 4 := unpackMachine4 2498355257
noncomputable def c5328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0cc8c3333cc0c100f40cc00c000c0004032
noncomputable def c5328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5328t⟩
theorem c5328t_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328t.values = true := by
  decide +kernel
noncomputable def c5328 : VerifiedNonhalting4 := ⟨c5328M,
  GhostNGram.check_neverHalts c5328M c5328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5328t_closed)⟩
noncomputable def c5329M : Machine 4 := unpackMachine4 2504643277
noncomputable def c5329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0038c3333cc0c100c80cc00c000c0004332
noncomputable def c5329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5329t⟩
theorem c5329t_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329t.values = true := by
  decide +kernel
noncomputable def c5329 : VerifiedNonhalting4 := ⟨c5329M,
  GhostNGram.check_neverHalts c5329M c5329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5329t_closed)⟩
noncomputable def c5330M : Machine 4 := unpackMachine4 2517443277
noncomputable def c5330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0038cf303040300330332
noncomputable def c5330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5330t⟩
theorem c5330t_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330t.values = true := by
  decide +kernel
noncomputable def c5330 : VerifiedNonhalting4 := ⟨c5330M,
  GhostNGram.check_neverHalts c5330M c5330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5330t_closed)⟩
noncomputable def c5331M : Machine 4 := unpackMachine4 2520643277
noncomputable def c5331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0038c3333cc0c100c80cc00c000c0004332
noncomputable def c5331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5331t⟩
theorem c5331t_closed : every (GhostNGram.checkLocal c5331M c5331S 1) c5331t.values = true := by
  decide +kernel
noncomputable def c5331 : VerifiedNonhalting4 := ⟨c5331M,
  GhostNGram.check_neverHalts c5331M c5331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5331t_closed)⟩
noncomputable def c5332M : Machine 4 := unpackMachine4 2536643277
noncomputable def c5332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c03e33cc0c100c00cc3004332
noncomputable def c5332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5332t⟩
theorem c5332t_closed : every (GhostNGram.checkLocal c5332M c5332S 1) c5332t.values = true := by
  decide +kernel
noncomputable def c5332 : VerifiedNonhalting4 := ⟨c5332M,
  GhostNGram.check_neverHalts c5332M c5332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5332t_closed)⟩
noncomputable def c5333M : Machine 4 := unpackMachine4 2549443277
noncomputable def c5333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf0ff803e03f8cf30f043cc03043f000c00f00330332
noncomputable def c5333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5333t⟩
theorem c5333t_closed : every (GhostNGram.checkLocal c5333M c5333S 1) c5333t.values = true := by
  decide +kernel
noncomputable def c5333 : VerifiedNonhalting4 := ⟨c5333M,
  GhostNGram.check_neverHalts c5333M c5333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5333t_closed)⟩
noncomputable def c5334M : Machine 4 := unpackMachine4 2552643277
noncomputable def c5334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf00f8cf303040300330332
noncomputable def c5334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5334t⟩
theorem c5334t_closed : every (GhostNGram.checkLocal c5334M c5334S 1) c5334t.values = true := by
  decide +kernel
noncomputable def c5334 : VerifiedNonhalting4 := ⟨c5334M,
  GhostNGram.check_neverHalts c5334M c5334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5334t_closed)⟩
noncomputable def c5335M : Machine 4 := unpackMachine4 2498275437
noncomputable def c5335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c1c3040fc00c3c3030f30fc
noncomputable def c5335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3fcf3ccc8f3233cf00f
noncomputable def c5335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5335tl c5335tr
noncomputable def c5335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5335t⟩
theorem c5335tl_closed : every (GhostNGram.checkLocal c5335M c5335S 1) c5335tl.values = true := by
  decide +kernel
theorem c5335tr_closed : every (GhostNGram.checkLocal c5335M c5335S 1) c5335tr.values = true := by
  decide +kernel
theorem c5335t_closed : every (GhostNGram.checkLocal c5335M c5335S 1) c5335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5335tl c5335tr (by decide +kernel) c5335tl_closed c5335tr_closed
noncomputable def c5335 : VerifiedNonhalting4 := ⟨c5335M,
  GhostNGram.check_neverHalts c5335M c5335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5335t_closed)⟩
noncomputable def c5336M : Machine 4 := unpackMachine4 2498291437
noncomputable def c5336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c5336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf0cc8fcdff34cf3f3340c13334ffcf3f03fcfff03cd
noncomputable def c5336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5336tl c5336tr
noncomputable def c5336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5336t⟩
theorem c5336tl_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336tl.values = true := by
  decide +kernel
theorem c5336tr_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336tr.values = true := by
  decide +kernel
theorem c5336t_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5336tl c5336tr (by decide +kernel) c5336tl_closed c5336tr_closed
noncomputable def c5336 : VerifiedNonhalting4 := ⟨c5336M,
  GhostNGram.check_neverHalts c5336M c5336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5336t_closed)⟩
noncomputable def c5337M : Machine 4 := unpackMachine4 2498299437
noncomputable def c5337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c5337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c5337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c5337tll c5337tlr
noncomputable def c5337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0d0334ccdf03430d030400d3034f0d
noncomputable def c5337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fcc0cf0cc8c333f37fcd00c8f33
noncomputable def c5337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5337trl c5337trr
noncomputable def c5337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c5337tl c5337tr
noncomputable def c5337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5337t⟩
theorem c5337tll_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337tll.values = true := by
  decide +kernel
theorem c5337tlr_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337tlr.values = true := by
  decide +kernel
theorem c5337tl_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c5337tll c5337tlr (by decide +kernel) c5337tll_closed c5337tlr_closed
theorem c5337trl_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337trl.values = true := by
  decide +kernel
theorem c5337trr_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337trr.values = true := by
  decide +kernel
theorem c5337tr_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5337trl c5337trr (by decide +kernel) c5337trl_closed c5337trr_closed
theorem c5337t_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c5337tl c5337tr (by decide +kernel) c5337tl_closed c5337tr_closed
noncomputable def c5337 : VerifiedNonhalting4 := ⟨c5337M,
  GhostNGram.check_neverHalts c5337M c5337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5337t_closed)⟩
noncomputable def c5338M : Machine 4 := unpackMachine4 2498371437
noncomputable def c5338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c33233cccfdfff00c1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c5338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5338t⟩
theorem c5338t_closed : every (GhostNGram.checkLocal c5338M c5338S 1) c5338t.values = true := by
  decide +kernel
noncomputable def c5338 : VerifiedNonhalting4 := ⟨c5338M,
  GhostNGram.check_neverHalts c5338M c5338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5338t_closed)⟩
noncomputable def c5339M : Machine 4 := unpackMachine4 2498379437
noncomputable def c5339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c5339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33233ccff30ff4ffd0f04cfdf3f7ffd
noncomputable def c5339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c5339tl c5339tr
noncomputable def c5339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5339t⟩
theorem c5339tl_closed : every (GhostNGram.checkLocal c5339M c5339S 1) c5339tl.values = true := by
  decide +kernel
theorem c5339tr_closed : every (GhostNGram.checkLocal c5339M c5339S 1) c5339tr.values = true := by
  decide +kernel
theorem c5339t_closed : every (GhostNGram.checkLocal c5339M c5339S 1) c5339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c5339tl c5339tr (by decide +kernel) c5339tl_closed c5339tr_closed
noncomputable def c5339 : VerifiedNonhalting4 := ⟨c5339M,
  GhostNGram.check_neverHalts c5339M c5339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5339t_closed)⟩
noncomputable def c5340M : Machine 4 := unpackMachine4 2498275457
noncomputable def c5340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0d00c00fc0304332
noncomputable def c5340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5340t⟩
theorem c5340t_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340t.values = true := by
  decide +kernel
noncomputable def c5340 : VerifiedNonhalting4 := ⟨c5340M,
  GhostNGram.check_neverHalts c5340M c5340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5340t_closed)⟩
noncomputable def c5341M : Machine 4 := unpackMachine4 2498315457
noncomputable def c5341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf3003cc0d00c00fc0304332
noncomputable def c5341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5341t⟩
theorem c5341t_closed : every (GhostNGram.checkLocal c5341M c5341S 1) c5341t.values = true := by
  decide +kernel
noncomputable def c5341 : VerifiedNonhalting4 := ⟨c5341M,
  GhostNGram.check_neverHalts c5341M c5341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5341t_closed)⟩
noncomputable def c5342M : Machine 4 := unpackMachine4 2498371457
noncomputable def c5342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0cc8cf3030403003f0c3d
noncomputable def c5342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5342t⟩
theorem c5342t_closed : every (GhostNGram.checkLocal c5342M c5342S 1) c5342t.values = true := by
  decide +kernel
noncomputable def c5342 : VerifiedNonhalting4 := ⟨c5342M,
  GhostNGram.check_neverHalts c5342M c5342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5342t_closed)⟩
noncomputable def c5343M : Machine 4 := unpackMachine4 2498379457
noncomputable def c5343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf0cc83fd3ff4cf303f43c130f43fc00c00fc0304cfd
noncomputable def c5343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5343t⟩
theorem c5343t_closed : every (GhostNGram.checkLocal c5343M c5343S 1) c5343t.values = true := by
  decide +kernel
noncomputable def c5343 : VerifiedNonhalting4 := ⟨c5343M,
  GhostNGram.check_neverHalts c5343M c5343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5343t_closed)⟩
noncomputable def c5344M : Machine 4 := unpackMachine4 2504643477
noncomputable def c5344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203070c130cb0fc00c303c03f3001
noncomputable def c5344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3ccf33cc8c0ef0cfcf3
noncomputable def c5344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5344tl c5344tr
noncomputable def c5344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5344t⟩
theorem c5344tl_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344tl.values = true := by
  decide +kernel
theorem c5344tr_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344tr.values = true := by
  decide +kernel
theorem c5344t_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5344tl c5344tr (by decide +kernel) c5344tl_closed c5344tr_closed
noncomputable def c5344 : VerifiedNonhalting4 := ⟨c5344M,
  GhostNGram.check_neverHalts c5344M c5344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5344t_closed)⟩
noncomputable def c5345M : Machine 4 := unpackMachine4 2517443477
noncomputable def c5345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203070c130c80fc00c003cc0f30fc
noncomputable def c5345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3ccf33cc8c0ef0cfcf3
noncomputable def c5345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5345tl c5345tr
noncomputable def c5345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5345t⟩
theorem c5345tl_closed : every (GhostNGram.checkLocal c5345M c5345S 1) c5345tl.values = true := by
  decide +kernel
theorem c5345tr_closed : every (GhostNGram.checkLocal c5345M c5345S 1) c5345tr.values = true := by
  decide +kernel
theorem c5345t_closed : every (GhostNGram.checkLocal c5345M c5345S 1) c5345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5345tl c5345tr (by decide +kernel) c5345tl_closed c5345tr_closed
noncomputable def c5345 : VerifiedNonhalting4 := ⟨c5345M,
  GhostNGram.check_neverHalts c5345M c5345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5345t_closed)⟩
noncomputable def c5346M : Machine 4 := unpackMachine4 2536643477
noncomputable def c5346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e33cc0c100c00fcf004332
noncomputable def c5346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5346t⟩
theorem c5346t_closed : every (GhostNGram.checkLocal c5346M c5346S 1) c5346t.values = true := by
  decide +kernel
noncomputable def c5346 : VerifiedNonhalting4 := ⟨c5346M,
  GhostNGram.check_neverHalts c5346M c5346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5346t_closed)⟩
noncomputable def c5347M : Machine 4 := unpackMachine4 2549443477
noncomputable def c5347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf30f8cf3030403003f0332
noncomputable def c5347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5347t⟩
theorem c5347t_closed : every (GhostNGram.checkLocal c5347M c5347S 1) c5347t.values = true := by
  decide +kernel
noncomputable def c5347 : VerifiedNonhalting4 := ⟨c5347M,
  GhostNGram.check_neverHalts c5347M c5347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5347t_closed)⟩
noncomputable def c5348M : Machine 4 := unpackMachine4 2517443497
noncomputable def c5348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc00304cff0333c0c3f0003f0c33033cc00c30000c0c030330c0c0f0
noncomputable def c5348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f00f3c3c0f0f3cc300f0cc3c030e03c383fc10f30433c100cc830f3
noncomputable def c5348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c5348tl c5348tr
noncomputable def c5348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c5348t⟩
theorem c5348tl_closed : every (GhostNGram.checkLocal c5348M c5348S 2) c5348tl.values = true := by
  decide +kernel
theorem c5348tr_closed : every (GhostNGram.checkLocal c5348M c5348S 2) c5348tr.values = true := by
  decide +kernel
theorem c5348t_closed : every (GhostNGram.checkLocal c5348M c5348S 2) c5348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c5348tl c5348tr (by decide +kernel) c5348tl_closed c5348tr_closed
noncomputable def c5348 : VerifiedNonhalting4 := ⟨c5348M,
  GhostNGram.check_neverHalts c5348M c5348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5348t_closed)⟩
noncomputable def c5349M : Machine 4 := unpackMachine4 2520643497
noncomputable def c5349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c5349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8cc13f0403230040c1cff0001c0070c1
noncomputable def c5349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c5349tll c5349tlr
noncomputable def c5349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33c03830eccc8f32003b30e
noncomputable def c5349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3c3c0cf3fcfff3303f0cf
noncomputable def c5349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c5349trl c5349trr
noncomputable def c5349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5349tl c5349tr
noncomputable def c5349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c5349t⟩
theorem c5349tll_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349tll.values = true := by
  decide +kernel
theorem c5349tlr_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349tlr.values = true := by
  decide +kernel
theorem c5349tl_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c5349tll c5349tlr (by decide +kernel) c5349tll_closed c5349tlr_closed
theorem c5349trl_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349trl.values = true := by
  decide +kernel
theorem c5349trr_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349trr.values = true := by
  decide +kernel
theorem c5349tr_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c5349trl c5349trr (by decide +kernel) c5349trl_closed c5349trr_closed
theorem c5349t_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5349tl c5349tr (by decide +kernel) c5349tl_closed c5349tr_closed
noncomputable def c5349 : VerifiedNonhalting4 := ⟨c5349M,
  GhostNGram.check_neverHalts c5349M c5349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5349t_closed)⟩
noncomputable def c5350M : Machine 4 := unpackMachine4 2549443497
noncomputable def c5350tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19545f0bbb085517c2eec21542ef89ac65503c2eec21540f0bbb0655001e26b215400789ac000000006019540000180855000006019542ef89ac
noncomputable def c5350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x432b85df0840006177201432a000f08410a8003c2100003c2ef000005f0bbc00020000eaf2a866177abc002185deaf00000003201
noncomputable def c5350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922188389052) c5350tll c5350tlr
noncomputable def c5350trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e177793000001be07d0ca800040f042a000103c0038003793002001e175aa862ef85d600000190e080002ee4382aa1801e17580082ef85d6
noncomputable def c5350trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa2785ddf8d0cadf0b45f042b7c2d17ea8980037e38550bbbd93d0ca8f0b45f655001bd93e154006f64f6550bbbd93c10a8f0b45f
noncomputable def c5350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49215519) c5350trl c5350trr
noncomputable def c5350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71640251425) c5350tl c5350tr
noncomputable def c5350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xbbe003c6177be163c2c0018000), (unpackWindows 7 3 5 0x8550ca8010aa190aa19540000), c5350t⟩
theorem c5350tll_closed : every (GhostNGram.checkLocal c5350M c5350S 2) c5350tll.values = true := by
  decide +kernel
theorem c5350tlr_closed : every (GhostNGram.checkLocal c5350M c5350S 2) c5350tlr.values = true := by
  decide +kernel
theorem c5350tl_closed : every (GhostNGram.checkLocal c5350M c5350S 2) c5350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922188389052) c5350tll c5350tlr (by decide +kernel) c5350tll_closed c5350tlr_closed
theorem c5350trl_closed : every (GhostNGram.checkLocal c5350M c5350S 2) c5350trl.values = true := by
  decide +kernel
theorem c5350trr_closed : every (GhostNGram.checkLocal c5350M c5350S 2) c5350trr.values = true := by
  decide +kernel
theorem c5350tr_closed : every (GhostNGram.checkLocal c5350M c5350S 2) c5350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49215519) c5350trl c5350trr (by decide +kernel) c5350trl_closed c5350trr_closed
theorem c5350t_closed : every (GhostNGram.checkLocal c5350M c5350S 2) c5350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71640251425) c5350tl c5350tr (by decide +kernel) c5350tl_closed c5350tr_closed
noncomputable def c5350 : VerifiedNonhalting4 := ⟨c5350M,
  GhostNGram.check_neverHalts c5350M c5350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5350t_closed)⟩
noncomputable def c5351M : Machine 4 := unpackMachine4 2552643497
noncomputable def c5351tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c5351tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cc13f040c1c3f03fccff30c1
noncomputable def c5351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c5351tll c5351tlr
noncomputable def c5351trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3ccc333cc833eccf8f33
noncomputable def c5351trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf303cf0f033cccf
noncomputable def c5351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c5351trl c5351trr
noncomputable def c5351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5351tl c5351tr
noncomputable def c5351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c5351t⟩
theorem c5351tll_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tll.values = true := by
  decide +kernel
theorem c5351tlr_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tlr.values = true := by
  decide +kernel
theorem c5351tl_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c5351tll c5351tlr (by decide +kernel) c5351tll_closed c5351tlr_closed
theorem c5351trl_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351trl.values = true := by
  decide +kernel
theorem c5351trr_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351trr.values = true := by
  decide +kernel
theorem c5351tr_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c5351trl c5351trr (by decide +kernel) c5351trl_closed c5351trr_closed
theorem c5351t_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5351tl c5351tr (by decide +kernel) c5351tl_closed c5351tr_closed
noncomputable def c5351 : VerifiedNonhalting4 := ⟨c5351M,
  GhostNGram.check_neverHalts c5351M c5351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5351t_closed)⟩
noncomputable def c5352M : Machine 4 := unpackMachine4 2517443577
noncomputable def c5352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c0cf003cc0f0c3cccc30f000c30300cc33f0
noncomputable def c5352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff040c13307cc1c3f03fc3cf3f3c03f33fc
noncomputable def c5352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c5352tll c5352tlr
noncomputable def c5352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce333830e3c3bf0e0fc8ff203c8cf2f3cbff2
noncomputable def c5352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff03cf0f33ccff3303ff0f
noncomputable def c5352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c5352trl c5352trr
noncomputable def c5352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5352tl c5352tr
noncomputable def c5352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5352t⟩
theorem c5352tll_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352tll.values = true := by
  decide +kernel
theorem c5352tlr_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352tlr.values = true := by
  decide +kernel
theorem c5352tl_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c5352tll c5352tlr (by decide +kernel) c5352tll_closed c5352tlr_closed
theorem c5352trl_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352trl.values = true := by
  decide +kernel
theorem c5352trr_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352trr.values = true := by
  decide +kernel
theorem c5352tr_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c5352trl c5352trr (by decide +kernel) c5352trl_closed c5352trr_closed
theorem c5352t_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5352tl c5352tr (by decide +kernel) c5352tl_closed c5352tr_closed
noncomputable def c5352 : VerifiedNonhalting4 := ⟨c5352M,
  GhostNGram.check_neverHalts c5352M c5352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5352t_closed)⟩
noncomputable def c5353M : Machine 4 := unpackMachine4 2549443577
noncomputable def c5353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c5353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13ff3ffcf3f03fccff00c1
noncomputable def c5353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5353tll c5353tlr
noncomputable def c5353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff833e3cfbf3e0fc8ff20cc8cf2f3cbff2
noncomputable def c5353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03ff0ffff8cf33fccccf
noncomputable def c5353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c5353trl c5353trr
noncomputable def c5353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c5353tl c5353tr
noncomputable def c5353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5353t⟩
theorem c5353tll_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353tll.values = true := by
  decide +kernel
theorem c5353tlr_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353tlr.values = true := by
  decide +kernel
theorem c5353tl_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5353tll c5353tlr (by decide +kernel) c5353tll_closed c5353tlr_closed
theorem c5353trl_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353trl.values = true := by
  decide +kernel
theorem c5353trr_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353trr.values = true := by
  decide +kernel
theorem c5353tr_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c5353trl c5353trr (by decide +kernel) c5353trl_closed c5353trr_closed
theorem c5353t_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c5353tl c5353tr (by decide +kernel) c5353tl_closed c5353tr_closed
noncomputable def c5353 : VerifiedNonhalting4 := ⟨c5353M,
  GhostNGram.check_neverHalts c5353M c5353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5353t_closed)⟩
noncomputable def c5354M : Machine 4 := unpackMachine4 3778251277
noncomputable def c5354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33230cccf300340cd00c000c0304032
noncomputable def c5354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5354t⟩
theorem c5354t_closed : every (GhostNGram.checkLocal c5354M c5354S 1) c5354t.values = true := by
  decide +kernel
noncomputable def c5354 : VerifiedNonhalting4 := ⟨c5354M,
  GhostNGram.check_neverHalts c5354M c5354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5354t_closed)⟩
noncomputable def c5355M : Machine 4 := unpackMachine4 3778251477
noncomputable def c5355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd30cb0c100c003c030700d
noncomputable def c5355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3fcf33ccbc3333ccccf
noncomputable def c5355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5355tl c5355tr
noncomputable def c5355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5355t⟩
theorem c5355tl_closed : every (GhostNGram.checkLocal c5355M c5355S 1) c5355tl.values = true := by
  decide +kernel
theorem c5355tr_closed : every (GhostNGram.checkLocal c5355M c5355S 1) c5355tr.values = true := by
  decide +kernel
theorem c5355t_closed : every (GhostNGram.checkLocal c5355M c5355S 1) c5355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5355tl c5355tr (by decide +kernel) c5355tl_closed c5355tr_closed
noncomputable def c5355 : VerifiedNonhalting4 := ⟨c5355M,
  GhostNGram.check_neverHalts c5355M c5355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5355t_closed)⟩
noncomputable def c5356M : Machine 4 := unpackMachine4 3778251497
noncomputable def c5356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3333cc0cf00340cd00c003c0304332
noncomputable def c5356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5356t⟩
theorem c5356t_closed : every (GhostNGram.checkLocal c5356M c5356S 1) c5356t.values = true := by
  decide +kernel
noncomputable def c5356 : VerifiedNonhalting4 := ⟨c5356M,
  GhostNGram.check_neverHalts c5356M c5356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5356t_closed)⟩
noncomputable def c5357M : Machine 4 := unpackMachine4 3778251577
noncomputable def c5357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc80cdc334c3203070c100c003cc00700d
noncomputable def c5357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf33cfcf303cb0f2f0ccc0f
noncomputable def c5357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5357tl c5357tr
noncomputable def c5357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5357t⟩
theorem c5357tl_closed : every (GhostNGram.checkLocal c5357M c5357S 1) c5357tl.values = true := by
  decide +kernel
theorem c5357tr_closed : every (GhostNGram.checkLocal c5357M c5357S 1) c5357tr.values = true := by
  decide +kernel
theorem c5357t_closed : every (GhostNGram.checkLocal c5357M c5357S 1) c5357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5357tl c5357tr (by decide +kernel) c5357tl_closed c5357tr_closed
noncomputable def c5357 : VerifiedNonhalting4 := ⟨c5357M,
  GhostNGram.check_neverHalts c5357M c5357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5357t_closed)⟩
noncomputable def c5358M : Machine 4 := unpackMachine4 3781467217
noncomputable def c5358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0038cf303340300304332
noncomputable def c5358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5358t⟩
theorem c5358t_closed : every (GhostNGram.checkLocal c5358M c5358S 1) c5358t.values = true := by
  decide +kernel
noncomputable def c5358 : VerifiedNonhalting4 := ⟨c5358M,
  GhostNGram.check_neverHalts c5358M c5358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5358t_closed)⟩
noncomputable def c5359M : Machine 4 := unpackMachine4 3797467217
noncomputable def c5359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0038cf303340300304332
noncomputable def c5359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5359t⟩
theorem c5359t_closed : every (GhostNGram.checkLocal c5359M c5359S 1) c5359t.values = true := by
  decide +kernel
noncomputable def c5359 : VerifiedNonhalting4 := ⟨c5359M,
  GhostNGram.check_neverHalts c5359M c5359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5359t_closed)⟩
noncomputable def c5360M : Machine 4 := unpackMachine4 3813467217
noncomputable def c5360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c03e33cc0cd00c0c300304332
noncomputable def c5360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5360t⟩
theorem c5360t_closed : every (GhostNGram.checkLocal c5360M c5360S 1) c5360t.values = true := by
  decide +kernel
noncomputable def c5360 : VerifiedNonhalting4 := ⟨c5360M,
  GhostNGram.check_neverHalts c5360M c5360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5360t_closed)⟩
noncomputable def c5361M : Machine 4 := unpackMachine4 3829467217
noncomputable def c5361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf0ff803e03f8cf30f343c103343f000c00f00304332
noncomputable def c5361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5361t⟩
theorem c5361t_closed : every (GhostNGram.checkLocal c5361M c5361S 1) c5361t.values = true := by
  decide +kernel
noncomputable def c5361 : VerifiedNonhalting4 := ⟨c5361M,
  GhostNGram.check_neverHalts c5361M c5361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5361t_closed)⟩
noncomputable def c5362M : Machine 4 := unpackMachine4 3778331277
noncomputable def c5362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fdc3f703203070c100c0c30303003d
noncomputable def c5362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33c3cfcf3fcf33cc8c3333cc0cf
noncomputable def c5362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5362tl c5362tr
noncomputable def c5362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5362t⟩
theorem c5362tl_closed : every (GhostNGram.checkLocal c5362M c5362S 1) c5362tl.values = true := by
  decide +kernel
theorem c5362tr_closed : every (GhostNGram.checkLocal c5362M c5362S 1) c5362tr.values = true := by
  decide +kernel
theorem c5362t_closed : every (GhostNGram.checkLocal c5362M c5362S 1) c5362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5362tl c5362tr (by decide +kernel) c5362tl_closed c5362tr_closed
noncomputable def c5362 : VerifiedNonhalting4 := ⟨c5362M,
  GhostNGram.check_neverHalts c5362M c5362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5362t_closed)⟩
noncomputable def c5363M : Machine 4 := unpackMachine4 3778331477
noncomputable def c5363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc80fdc3f7c3203070c100c0c3030f303d
noncomputable def c5363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3ccccffccbc3333cfccf
noncomputable def c5363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5363tl c5363tr
noncomputable def c5363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5363t⟩
theorem c5363tl_closed : every (GhostNGram.checkLocal c5363M c5363S 1) c5363tl.values = true := by
  decide +kernel
theorem c5363tr_closed : every (GhostNGram.checkLocal c5363M c5363S 1) c5363tr.values = true := by
  decide +kernel
theorem c5363t_closed : every (GhostNGram.checkLocal c5363M c5363S 1) c5363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5363tl c5363tr (by decide +kernel) c5363tl_closed c5363tr_closed
noncomputable def c5363 : VerifiedNonhalting4 := ⟨c5363M,
  GhostNGram.check_neverHalts c5363M c5363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5363t_closed)⟩
noncomputable def c5364M : Machine 4 := unpackMachine4 3813547217
noncomputable def c5364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30f3c33230fbc3e03f4cfd00c3c300307cfd
noncomputable def c5364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5364t⟩
theorem c5364t_closed : every (GhostNGram.checkLocal c5364M c5364S 1) c5364t.values = true := by
  decide +kernel
noncomputable def c5364 : VerifiedNonhalting4 := ⟨c5364M,
  GhostNGram.check_neverHalts c5364M c5364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5364t_closed)⟩
noncomputable def c5365M : Machine 4 := unpackMachine4 5061443257
noncomputable def c5365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0338c3333cc0320cc800100c000c030400e
noncomputable def c5365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5365t⟩
theorem c5365t_closed : every (GhostNGram.checkLocal c5365M c5365S 1) c5365t.values = true := by
  decide +kernel
noncomputable def c5365 : VerifiedNonhalting4 := ⟨c5365M,
  GhostNGram.check_neverHalts c5365M c5365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5365t_closed)⟩
noncomputable def c5366M : Machine 4 := unpackMachine4 5061443457
noncomputable def c5366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00380ce33cc0c100c003c3004332
noncomputable def c5366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5366t⟩
theorem c5366t_closed : every (GhostNGram.checkLocal c5366M c5366S 1) c5366t.values = true := by
  decide +kernel
noncomputable def c5366 : VerifiedNonhalting4 := ⟨c5366M,
  GhostNGram.check_neverHalts c5366M c5366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5366t_closed)⟩
noncomputable def c5367M : Machine 4 := unpackMachine4 5064651217
noncomputable def c5367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0338cf300340300304332
noncomputable def c5367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5367t⟩
theorem c5367t_closed : every (GhostNGram.checkLocal c5367M c5367S 1) c5367t.values = true := by
  decide +kernel
noncomputable def c5367 : VerifiedNonhalting4 := ⟨c5367M,
  GhostNGram.check_neverHalts c5367M c5367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5367t_closed)⟩
noncomputable def c5368M : Machine 4 := unpackMachine4 5093443297
noncomputable def c5368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc33200c0c0c03040fe
noncomputable def c5368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5368t⟩
theorem c5368t_closed : every (GhostNGram.checkLocal c5368M c5368S 1) c5368t.values = true := by
  decide +kernel
noncomputable def c5368 : VerifiedNonhalting4 := ⟨c5368M,
  GhostNGram.check_neverHalts c5368M c5368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5368t_closed)⟩
noncomputable def c5369M : Machine 4 := unpackMachine4 5093443337
noncomputable def c5369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0fe33cc0c100c000c3030332
noncomputable def c5369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5369t⟩
theorem c5369t_closed : every (GhostNGram.checkLocal c5369M c5369S 1) c5369t.values = true := by
  decide +kernel
noncomputable def c5369 : VerifiedNonhalting4 := ⟨c5369M,
  GhostNGram.check_neverHalts c5369M c5369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5369t_closed)⟩
noncomputable def c5370M : Machine 4 := unpackMachine4 5093443537
noncomputable def c5370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff303f83c10cc83fe3ff0cfc0ff0c3c00c03f003f00c1
noncomputable def c5370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5370t⟩
theorem c5370t_closed : every (GhostNGram.checkLocal c5370M c5370S 1) c5370t.values = true := by
  decide +kernel
noncomputable def c5370 : VerifiedNonhalting4 := ⟨c5370M,
  GhostNGram.check_neverHalts c5370M c5370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5370t_closed)⟩
noncomputable def c5371M : Machine 4 := unpackMachine4 5093443577
noncomputable def c5371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf03f8cf3030403030f0332
noncomputable def c5371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5371t⟩
theorem c5371t_closed : every (GhostNGram.checkLocal c5371M c5371S 1) c5371t.values = true := by
  decide +kernel
noncomputable def c5371 : VerifiedNonhalting4 := ⟨c5371M,
  GhostNGram.check_neverHalts c5371M c5371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5371t_closed)⟩
noncomputable def c5372M : Machine 4 := unpackMachine4 5096651217
noncomputable def c5372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33e03f8cf33304c0d00c30300304332
noncomputable def c5372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5372t⟩
theorem c5372t_closed : every (GhostNGram.checkLocal c5372M c5372S 1) c5372t.values = true := by
  decide +kernel
noncomputable def c5372 : VerifiedNonhalting4 := ⟨c5372M,
  GhostNGram.check_neverHalts c5372M c5372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5372t_closed)⟩
noncomputable def c5373M : Machine 4 := unpackMachine4 15298243237
noncomputable def c5373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3fcc8cf30fff332c304332f330030c030ccc0304f32
noncomputable def c5373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5373t⟩
theorem c5373t_closed : every (GhostNGram.checkLocal c5373M c5373S 1) c5373t.values = true := by
  decide +kernel
noncomputable def c5373 : VerifiedNonhalting4 := ⟨c5373M,
  GhostNGram.check_neverHalts c5373M c5373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5373t_closed)⟩
noncomputable def c5374M : Machine 4 := unpackMachine4 15298251257
noncomputable def c5374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3fcc8cf30fff332c03433203040303333cccc304f32
noncomputable def c5374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5374t⟩
theorem c5374t_closed : every (GhostNGram.checkLocal c5374M c5374S 1) c5374t.values = true := by
  decide +kernel
noncomputable def c5374 : VerifiedNonhalting4 := ⟨c5374M,
  GhostNGram.check_neverHalts c5374M c5374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5374t_closed)⟩
noncomputable def c5375M : Machine 4 := unpackMachine4 15298267257
noncomputable def c5375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33230cb00d00cbc320307cccc007c0c00c0c0c33330c1
noncomputable def c5375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffcf303ffc33fcc8c3333cf0ff
noncomputable def c5375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5375tl c5375tr
noncomputable def c5375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5375t⟩
theorem c5375tl_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tl.values = true := by
  decide +kernel
theorem c5375tr_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tr.values = true := by
  decide +kernel
theorem c5375t_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5375tl c5375tr (by decide +kernel) c5375tl_closed c5375tr_closed
noncomputable def c5375 : VerifiedNonhalting4 := ⟨c5375M,
  GhostNGram.check_neverHalts c5375M c5375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5375t_closed)⟩
noncomputable def c5376M : Machine 4 := unpackMachine4 15298291257
noncomputable def c5376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fff30d033433233300c100c0c300cc300d
noncomputable def c5376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5376t⟩
theorem c5376t_closed : every (GhostNGram.checkLocal c5376M c5376S 1) c5376t.values = true := by
  decide +kernel
noncomputable def c5376 : VerifiedNonhalting4 := ⟨c5376M,
  GhostNGram.check_neverHalts c5376M c5376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5376t_closed)⟩
noncomputable def c5377M : Machine 4 := unpackMachine4 15298347257
noncomputable def c5377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccb0c1c0f4c32f33300100c3c0c33300c1
noncomputable def c5377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff33cfcf33ccbf32f0cccff
noncomputable def c5377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5377tl c5377tr
noncomputable def c5377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5377t⟩
theorem c5377tl_closed : every (GhostNGram.checkLocal c5377M c5377S 1) c5377tl.values = true := by
  decide +kernel
theorem c5377tr_closed : every (GhostNGram.checkLocal c5377M c5377S 1) c5377tr.values = true := by
  decide +kernel
theorem c5377t_closed : every (GhostNGram.checkLocal c5377M c5377S 1) c5377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5377tl c5377tr (by decide +kernel) c5377tl_closed c5377tr_closed
noncomputable def c5377 : VerifiedNonhalting4 := ⟨c5377M,
  GhostNGram.check_neverHalts c5377M c5377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5377t_closed)⟩
noncomputable def c5378M : Machine 4 := unpackMachine4 15298371257
noncomputable def c5378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccf33fcf3fdc3f43fd0cc83c13f300c13fc003033c03f0333303d
noncomputable def c5378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5378t⟩
theorem c5378t_closed : every (GhostNGram.checkLocal c5378M c5378S 1) c5378t.values = true := by
  decide +kernel
noncomputable def c5378 : VerifiedNonhalting4 := ⟨c5378M,
  GhostNGram.check_neverHalts c5378M c5378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5378t_closed)⟩
noncomputable def c5379M : Machine 4 := unpackMachine4 15301443277
noncomputable def c5379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c038cf30ffcf320ccb33203040303333cccc307f32
noncomputable def c5379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5379t⟩
theorem c5379t_closed : every (GhostNGram.checkLocal c5379M c5379S 1) c5379t.values = true := by
  decide +kernel
noncomputable def c5379 : VerifiedNonhalting4 := ⟨c5379M,
  GhostNGram.check_neverHalts c5379M c5379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5379t_closed)⟩
noncomputable def c5380M : Machine 4 := unpackMachine4 15304643277
noncomputable def c5380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0c100cb032f33000100c0c0c33300c1
noncomputable def c5380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff33cfcf3fccb00e30cc0ff
noncomputable def c5380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5380tl c5380tr
noncomputable def c5380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5380t⟩
theorem c5380tl_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380tl.values = true := by
  decide +kernel
theorem c5380tr_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380tr.values = true := by
  decide +kernel
theorem c5380t_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5380tl c5380tr (by decide +kernel) c5380tl_closed c5380tr_closed
noncomputable def c5380 : VerifiedNonhalting4 := ⟨c5380M,
  GhostNGram.check_neverHalts c5380M c5380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5380t_closed)⟩
noncomputable def c5381M : Machine 4 := unpackMachine4 15307843277
noncomputable def c5381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8032c0c8332f3300c100c0c0c33330c1
noncomputable def c5381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3cc0ffc038c3333cf0ff
noncomputable def c5381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5381tl c5381tr
noncomputable def c5381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5381t⟩
theorem c5381tl_closed : every (GhostNGram.checkLocal c5381M c5381S 1) c5381tl.values = true := by
  decide +kernel
theorem c5381tr_closed : every (GhostNGram.checkLocal c5381M c5381S 1) c5381tr.values = true := by
  decide +kernel
theorem c5381t_closed : every (GhostNGram.checkLocal c5381M c5381S 1) c5381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5381tl c5381tr (by decide +kernel) c5381tl_closed c5381tr_closed
noncomputable def c5381 : VerifiedNonhalting4 := ⟨c5381M,
  GhostNGram.check_neverHalts c5381M c5381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5381t_closed)⟩
noncomputable def c5382M : Machine 4 := unpackMachine4 15320643277
noncomputable def c5382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c00730010030430cc000c0300ccc0300001
noncomputable def c5382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0c3cc00ff303fc303300cc8000e3003b3033
noncomputable def c5382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c5382tl c5382tr
noncomputable def c5382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c5382t⟩
theorem c5382tl_closed : every (GhostNGram.checkLocal c5382M c5382S 2) c5382tl.values = true := by
  decide +kernel
theorem c5382tr_closed : every (GhostNGram.checkLocal c5382M c5382S 2) c5382tr.values = true := by
  decide +kernel
theorem c5382t_closed : every (GhostNGram.checkLocal c5382M c5382S 2) c5382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c5382tl c5382tr (by decide +kernel) c5382tl_closed c5382tr_closed
noncomputable def c5382 : VerifiedNonhalting4 := ⟨c5382M,
  GhostNGram.check_neverHalts c5382M c5382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5382t_closed)⟩
noncomputable def c5383M : Machine 4 := unpackMachine4 15323843277
noncomputable def c5383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32c0c8c320ccbccc0307c0c00c0c0c33330c1
noncomputable def c5383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffcf303ffc33c038c3333cf0ff
noncomputable def c5383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5383tl c5383tr
noncomputable def c5383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5383t⟩
theorem c5383tl_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383tl.values = true := by
  decide +kernel
theorem c5383tr_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383tr.values = true := by
  decide +kernel
theorem c5383t_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5383tl c5383tr (by decide +kernel) c5383tl_closed c5383tr_closed
noncomputable def c5383 : VerifiedNonhalting4 := ⟨c5383M,
  GhostNGram.check_neverHalts c5383M c5383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5383t_closed)⟩
noncomputable def c5384M : Machine 4 := unpackMachine4 15327043277
noncomputable def c5384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32c0c8332cccbccc0307c0c00c0c0c33330c1
noncomputable def c5384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fccf330cfc33f3cccff
noncomputable def c5384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5384tl c5384tr
noncomputable def c5384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5384t⟩
theorem c5384tl_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384tl.values = true := by
  decide +kernel
theorem c5384tr_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384tr.values = true := by
  decide +kernel
theorem c5384t_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5384tl c5384tr (by decide +kernel) c5384tl_closed c5384tr_closed
noncomputable def c5384 : VerifiedNonhalting4 := ⟨c5384M,
  GhostNGram.check_neverHalts c5384M c5384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5384t_closed)⟩
noncomputable def c5385M : Machine 4 := unpackMachine4 15336643277
noncomputable def c5385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c304332ccc8c0100c0cccf3300c1
noncomputable def c5385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcf300fb03e33cc3ff
noncomputable def c5385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5385tl c5385tr
noncomputable def c5385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5385t⟩
theorem c5385tl_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385tl.values = true := by
  decide +kernel
theorem c5385tr_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385tr.values = true := by
  decide +kernel
theorem c5385t_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5385tl c5385tr (by decide +kernel) c5385tl_closed c5385tr_closed
noncomputable def c5385 : VerifiedNonhalting4 := ⟨c5385M,
  GhostNGram.check_neverHalts c5385M c5385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5385t_closed)⟩
noncomputable def c5386M : Machine 4 := unpackMachine4 15339843277
noncomputable def c5386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332c0c8c32cccbccc0307c0c00c0c0c33330c1
noncomputable def c5386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fccf330cfc33f3cccff
noncomputable def c5386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c5386tl c5386tr
noncomputable def c5386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5386t⟩
theorem c5386tl_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tl.values = true := by
  decide +kernel
theorem c5386tr_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tr.values = true := by
  decide +kernel
theorem c5386t_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c5386tl c5386tr (by decide +kernel) c5386tl_closed c5386tr_closed
noncomputable def c5386 : VerifiedNonhalting4 := ⟨c5386M,
  GhostNGram.check_neverHalts c5386M c5386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5386t_closed)⟩
noncomputable def c5387M : Machine 4 := unpackMachine4 15343043277
noncomputable def c5387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0320ccb332f3300c100c0c0c33330c1
noncomputable def c5387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3cc0ffc0f8c3333cf0ff
noncomputable def c5387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5387tl c5387tr
noncomputable def c5387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5387t⟩
theorem c5387tl_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387tl.values = true := by
  decide +kernel
theorem c5387tr_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387tr.values = true := by
  decide +kernel
theorem c5387t_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5387tl c5387tr (by decide +kernel) c5387tl_closed c5387tr_closed
noncomputable def c5387 : VerifiedNonhalting4 := ⟨c5387M,
  GhostNGram.check_neverHalts c5387M c5387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5387t_closed)⟩
noncomputable def c5388M : Machine 4 := unpackMachine4 15352643277
noncomputable def c5388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33eccf8cf3330433200c0ccc030703e
noncomputable def c5388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5388t⟩
theorem c5388t_closed : every (GhostNGram.checkLocal c5388M c5388S 1) c5388t.values = true := by
  decide +kernel
noncomputable def c5388 : VerifiedNonhalting4 := ⟨c5388M,
  GhostNGram.check_neverHalts c5388M c5388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5388t_closed)⟩
noncomputable def c5389M : Machine 4 := unpackMachine4 15359043277
noncomputable def c5389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ffc0f8cf303040303330332
noncomputable def c5389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5389t⟩
theorem c5389t_closed : every (GhostNGram.checkLocal c5389M c5389S 1) c5389t.values = true := by
  decide +kernel
noncomputable def c5389 : VerifiedNonhalting4 := ⟨c5389M,
  GhostNGram.check_neverHalts c5389M c5389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5389t_closed)⟩
noncomputable def c5390M : Machine 4 := unpackMachine4 15298291297
noncomputable def c5390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33000c1ccfc33ff00c3303f30cc3c00330000c330300ccc33cf0
noncomputable def c5390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3f00ffc3cf3300fcc33f33f340332303340ccd30f3430f3
noncomputable def c5390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c5390tl c5390tr
noncomputable def c5390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c5390t⟩
theorem c5390tl_closed : every (GhostNGram.checkLocal c5390M c5390S 2) c5390tl.values = true := by
  decide +kernel
theorem c5390tr_closed : every (GhostNGram.checkLocal c5390M c5390S 2) c5390tr.values = true := by
  decide +kernel
theorem c5390t_closed : every (GhostNGram.checkLocal c5390M c5390S 2) c5390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c5390tl c5390tr (by decide +kernel) c5390tl_closed c5390tr_closed
noncomputable def c5390 : VerifiedNonhalting4 := ⟨c5390M,
  GhostNGram.check_neverHalts c5390M c5390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5390t_closed)⟩
noncomputable def c5391M : Machine 4 := unpackMachine4 15298307297
noncomputable def c5391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3040cdc337ccc00c0c3033300c1
noncomputable def c5391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf33ccbf3233cf03f
noncomputable def c5391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5391tl c5391tr
noncomputable def c5391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5391t⟩
theorem c5391tl_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391tl.values = true := by
  decide +kernel
theorem c5391tr_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391tr.values = true := by
  decide +kernel
theorem c5391t_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5391tl c5391tr (by decide +kernel) c5391tl_closed c5391tr_closed
noncomputable def c5391 : VerifiedNonhalting4 := ⟨c5391M,
  GhostNGram.check_neverHalts c5391M c5391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5391t_closed)⟩
noncomputable def c5392M : Machine 4 := unpackMachine4 15298371297
noncomputable def c5392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f073fcc0030733cccc33033cc0ff33300c0ffc33ff0ccfc00030cc0c033f003fc030cc
noncomputable def c5392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303fc3ff3300fc03ffcc3ccc0330c3cc033203ff4cffd03cc833f3
noncomputable def c5392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c5392tl c5392tr
noncomputable def c5392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c5392t⟩
theorem c5392tl_closed : every (GhostNGram.checkLocal c5392M c5392S 2) c5392tl.values = true := by
  decide +kernel
theorem c5392tr_closed : every (GhostNGram.checkLocal c5392M c5392S 2) c5392tr.values = true := by
  decide +kernel
theorem c5392t_closed : every (GhostNGram.checkLocal c5392M c5392S 2) c5392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c5392tl c5392tr (by decide +kernel) c5392tl_closed c5392tr_closed
noncomputable def c5392 : VerifiedNonhalting4 := ⟨c5392M,
  GhostNGram.check_neverHalts c5392M c5392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5392t_closed)⟩
noncomputable def c5393M : Machine 4 := unpackMachine4 15298387297
noncomputable def c5393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc833203f70fdcccbccc0307c0c00c0c3033330c1
noncomputable def c5393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffccf3f3cfff2cfc8ff2c0cf03f
noncomputable def c5393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5393tl c5393tr
noncomputable def c5393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5393t⟩
theorem c5393tl_closed : every (GhostNGram.checkLocal c5393M c5393S 1) c5393tl.values = true := by
  decide +kernel
theorem c5393tr_closed : every (GhostNGram.checkLocal c5393M c5393S 1) c5393tr.values = true := by
  decide +kernel
theorem c5393t_closed : every (GhostNGram.checkLocal c5393M c5393S 1) c5393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5393tl c5393tr (by decide +kernel) c5393tl_closed c5393tr_closed
noncomputable def c5393 : VerifiedNonhalting4 := ⟨c5393M,
  GhostNGram.check_neverHalts c5393M c5393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5393t_closed)⟩
noncomputable def c5394M : Machine 4 := unpackMachine4 15298291437
noncomputable def c5394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c5394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ffff3433233cfccd0f340c13ff3ffc3334fcd
noncomputable def c5394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5394tl c5394tr
noncomputable def c5394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5394t⟩
theorem c5394tl_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394tl.values = true := by
  decide +kernel
theorem c5394tr_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394tr.values = true := by
  decide +kernel
theorem c5394t_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5394tl c5394tr (by decide +kernel) c5394tl_closed c5394tr_closed
noncomputable def c5394 : VerifiedNonhalting4 := ⟨c5394M,
  GhostNGram.check_neverHalts c5394M c5394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5394t_closed)⟩
noncomputable def c5395M : Machine 4 := unpackMachine4 15298299437
noncomputable def c5395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x340010304ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c5395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff303fcf330cc8c3333cffcdf334fcdfc37c0d0c34f0d3334032
noncomputable def c5395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c5395tl c5395tr
noncomputable def c5395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5395t⟩
theorem c5395tl_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tl.values = true := by
  decide +kernel
theorem c5395tr_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tr.values = true := by
  decide +kernel
theorem c5395t_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c5395tl c5395tr (by decide +kernel) c5395tl_closed c5395tr_closed
noncomputable def c5395 : VerifiedNonhalting4 := ⟨c5395M,
  GhostNGram.check_neverHalts c5395M c5395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5395t_closed)⟩
noncomputable def c5396M : Machine 4 := unpackMachine4 15298371437
noncomputable def c5396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3fff3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c5396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5396t⟩
theorem c5396t_closed : every (GhostNGram.checkLocal c5396M c5396S 1) c5396t.values = true := by
  decide +kernel
noncomputable def c5396 : VerifiedNonhalting4 := ⟨c5396M,
  GhostNGram.check_neverHalts c5396M c5396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5396t_closed)⟩
noncomputable def c5397M : Machine 4 := unpackMachine4 15298379437
noncomputable def c5397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13ff3ffc0304cfc00c3c30f0f3cfc
noncomputable def c5397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf33fcfffdf3f43fd3ff4332
noncomputable def c5397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5397tl c5397tr
noncomputable def c5397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5397t⟩
theorem c5397tl_closed : every (GhostNGram.checkLocal c5397M c5397S 1) c5397tl.values = true := by
  decide +kernel
theorem c5397tr_closed : every (GhostNGram.checkLocal c5397M c5397S 1) c5397tr.values = true := by
  decide +kernel
theorem c5397t_closed : every (GhostNGram.checkLocal c5397M c5397S 1) c5397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5397tl c5397tr (by decide +kernel) c5397tl_closed c5397tr_closed
noncomputable def c5397 : VerifiedNonhalting4 := ⟨c5397M,
  GhostNGram.check_neverHalts c5397M c5397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5397t_closed)⟩
noncomputable def c5398M : Machine 4 := unpackMachine4 15298275457
noncomputable def c5398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fffc0d0ccbcfc00c0cfc0307033
noncomputable def c5398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5398t⟩
theorem c5398t_closed : every (GhostNGram.checkLocal c5398M c5398S 1) c5398t.values = true := by
  decide +kernel
noncomputable def c5398 : VerifiedNonhalting4 := ⟨c5398M,
  GhostNGram.check_neverHalts c5398M c5398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5398t_closed)⟩
noncomputable def c5399M : Machine 4 := unpackMachine4 15298315457
noncomputable def c5399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d33340c133f0ffcf037cf03fc3f3000c3c3033c3ff0
noncomputable def c5399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f0ffcc3f0fccff30cfc33303cffcd0f34fcd0cc8cf3
noncomputable def c5399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5399tl c5399tr
noncomputable def c5399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5399t⟩
theorem c5399tl_closed : every (GhostNGram.checkLocal c5399M c5399S 1) c5399tl.values = true := by
  decide +kernel
theorem c5399tr_closed : every (GhostNGram.checkLocal c5399M c5399S 1) c5399tr.values = true := by
  decide +kernel
theorem c5399t_closed : every (GhostNGram.checkLocal c5399M c5399S 1) c5399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5399tl c5399tr (by decide +kernel) c5399tl_closed c5399tr_closed
noncomputable def c5399 : VerifiedNonhalting4 := ⟨c5399M,
  GhostNGram.check_neverHalts c5399M c5399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5399t_closed)⟩
noncomputable def c5400M : Machine 4 := unpackMachine4 15298371457
noncomputable def c5400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0cc8cf3030403033f3c3d
noncomputable def c5400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5400t⟩
theorem c5400t_closed : every (GhostNGram.checkLocal c5400M c5400S 1) c5400t.values = true := by
  decide +kernel
noncomputable def c5400 : VerifiedNonhalting4 := ⟨c5400M,
  GhostNGram.check_neverHalts c5400M c5400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5400t_closed)⟩
noncomputable def c5401M : Machine 4 := unpackMachine4 15298379457
noncomputable def c5401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ccff3fff43fd3ff433233f43c1f0f4ffc00c0cfc0307cfd
noncomputable def c5401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5401t⟩
theorem c5401t_closed : every (GhostNGram.checkLocal c5401M c5401S 1) c5401t.values = true := by
  decide +kernel
noncomputable def c5401 : VerifiedNonhalting4 := ⟨c5401M,
  GhostNGram.check_neverHalts c5401M c5401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5401t_closed)⟩
noncomputable def c5402M : Machine 4 := unpackMachine4 15301443477
noncomputable def c5402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f33fcf0f30fc33f03f0cfc00f000c3030c3c303c
noncomputable def c5402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb3c13f07fc13307cc1fff00c1c3043c1
noncomputable def c5402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c5402tll c5402tlr
noncomputable def c5402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf338fce3c3bf0e333bc0e0c3bf32ccc8f32303b30e
noncomputable def c5402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff3fcfff3f0cccf3f3cccff
noncomputable def c5402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c5402trl c5402trr
noncomputable def c5402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5402tl c5402tr
noncomputable def c5402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5402t⟩
theorem c5402tll_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402tll.values = true := by
  decide +kernel
theorem c5402tlr_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402tlr.values = true := by
  decide +kernel
theorem c5402tl_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c5402tll c5402tlr (by decide +kernel) c5402tll_closed c5402tlr_closed
theorem c5402trl_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402trl.values = true := by
  decide +kernel
theorem c5402trr_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402trr.values = true := by
  decide +kernel
theorem c5402tr_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c5402trl c5402trr (by decide +kernel) c5402trl_closed c5402trr_closed
theorem c5402t_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5402tl c5402tr (by decide +kernel) c5402tl_closed c5402tr_closed
noncomputable def c5402 : VerifiedNonhalting4 := ⟨c5402M,
  GhostNGram.check_neverHalts c5402M c5402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5402t_closed)⟩
noncomputable def c5403M : Machine 4 := unpackMachine4 15304643477
noncomputable def c5403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fc3ff33cfc0ef0cccfff0c80c130c8cfc00c3c3cc004332
noncomputable def c5403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5403t⟩
theorem c5403t_closed : every (GhostNGram.checkLocal c5403M c5403S 1) c5403t.values = true := by
  decide +kernel
noncomputable def c5403 : VerifiedNonhalting4 := ⟨c5403M,
  GhostNGram.check_neverHalts c5403M c5403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5403t_closed)⟩
noncomputable def c5404M : Machine 4 := unpackMachine4 15307843477
noncomputable def c5404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332c0cbc32cccbcfc0307c3c00c0c3c33f30c1
noncomputable def c5404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fccf330cfc33f3cccff
noncomputable def c5404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c5404tl c5404tr
noncomputable def c5404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5404t⟩
theorem c5404tl_closed : every (GhostNGram.checkLocal c5404M c5404S 1) c5404tl.values = true := by
  decide +kernel
theorem c5404tr_closed : every (GhostNGram.checkLocal c5404M c5404S 1) c5404tr.values = true := by
  decide +kernel
theorem c5404t_closed : every (GhostNGram.checkLocal c5404M c5404S 1) c5404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c5404tl c5404tr (by decide +kernel) c5404tl_closed c5404tr_closed
noncomputable def c5404 : VerifiedNonhalting4 := ⟨c5404M,
  GhostNGram.check_neverHalts c5404M c5404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5404t_closed)⟩
noncomputable def c5405M : Machine 4 := unpackMachine4 15311043477
noncomputable def c5405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffc332f03bcfc00c0cfc0307033
noncomputable def c5405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5405t⟩
theorem c5405t_closed : every (GhostNGram.checkLocal c5405M c5405S 1) c5405t.values = true := by
  decide +kernel
noncomputable def c5405 : VerifiedNonhalting4 := ⟨c5405M,
  GhostNGram.check_neverHalts c5405M c5405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5405t_closed)⟩
noncomputable def c5406M : Machine 4 := unpackMachine4 15317443477
noncomputable def c5406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffccf3f03bc3333fc0c1f0cbc3c00c0c3c33f0332
noncomputable def c5406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5406t⟩
theorem c5406t_closed : every (GhostNGram.checkLocal c5406M c5406S 1) c5406t.values = true := by
  decide +kernel
noncomputable def c5406 : VerifiedNonhalting4 := ⟨c5406M,
  GhostNGram.check_neverHalts c5406M c5406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5406t_closed)⟩
noncomputable def c5407M : Machine 4 := unpackMachine4 15323843477
noncomputable def c5407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe00cbc320cc8cfc00c0c3cf0f00c1
noncomputable def c5407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3fccf3f038c33f0cc0ff
noncomputable def c5407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c5407tl c5407tr
noncomputable def c5407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5407t⟩
theorem c5407tl_closed : every (GhostNGram.checkLocal c5407M c5407S 1) c5407tl.values = true := by
  decide +kernel
theorem c5407tr_closed : every (GhostNGram.checkLocal c5407M c5407S 1) c5407tr.values = true := by
  decide +kernel
theorem c5407t_closed : every (GhostNGram.checkLocal c5407M c5407S 1) c5407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c5407tl c5407tr (by decide +kernel) c5407tl_closed c5407tr_closed
noncomputable def c5407 : VerifiedNonhalting4 := ⟨c5407M,
  GhostNGram.check_neverHalts c5407M c5407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5407t_closed)⟩
noncomputable def c5408M : Machine 4 := unpackMachine4 15336643477
noncomputable def c5408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e33cc0c100c0cfcf004332
noncomputable def c5408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5408t⟩
theorem c5408t_closed : every (GhostNGram.checkLocal c5408M c5408S 1) c5408t.values = true := by
  decide +kernel
noncomputable def c5408 : VerifiedNonhalting4 := ⟨c5408M,
  GhostNGram.check_neverHalts c5408M c5408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5408t_closed)⟩
noncomputable def c5409M : Machine 4 := unpackMachine4 15339843477
noncomputable def c5409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fc3fff0cccf333ffc320cc8cfc00c3c3c0307c3e
noncomputable def c5409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5409t⟩
theorem c5409t_closed : every (GhostNGram.checkLocal c5409M c5409S 1) c5409t.values = true := by
  decide +kernel
noncomputable def c5409 : VerifiedNonhalting4 := ⟨c5409M,
  GhostNGram.check_neverHalts c5409M c5409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5409t_closed)⟩
noncomputable def c5410M : Machine 4 := unpackMachine4 15343043477
noncomputable def c5410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fc3fff0cccf333ffc320cc8cfc00c3c3c0307c3e
noncomputable def c5410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5410t⟩
theorem c5410t_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410t.values = true := by
  decide +kernel
noncomputable def c5410 : VerifiedNonhalting4 := ⟨c5410M,
  GhostNGram.check_neverHalts c5410M c5410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5410t_closed)⟩
noncomputable def c5411M : Machine 4 := unpackMachine4 15349443477
noncomputable def c5411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0f8cf3030403033f0332
noncomputable def c5411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5411t⟩
theorem c5411t_closed : every (GhostNGram.checkLocal c5411M c5411S 1) c5411t.values = true := by
  decide +kernel
noncomputable def c5411 : VerifiedNonhalting4 := ⟨c5411M,
  GhostNGram.check_neverHalts c5411M c5411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5411t_closed)⟩
noncomputable def c5412M : Machine 4 := unpackMachine4 15355843477
noncomputable def c5412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0f80c1f0c8332f3f0ffc00c3c3c33f3ffc
noncomputable def c5412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcff333ffcfffffbc33f3f83fe3ff8cf3
noncomputable def c5412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5412tl c5412tr
noncomputable def c5412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5412t⟩
theorem c5412tl_closed : every (GhostNGram.checkLocal c5412M c5412S 1) c5412tl.values = true := by
  decide +kernel
theorem c5412tr_closed : every (GhostNGram.checkLocal c5412M c5412S 1) c5412tr.values = true := by
  decide +kernel
theorem c5412t_closed : every (GhostNGram.checkLocal c5412M c5412S 1) c5412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5412tl c5412tr (by decide +kernel) c5412tl_closed c5412tr_closed
noncomputable def c5412 : VerifiedNonhalting4 := ⟨c5412M,
  GhostNGram.check_neverHalts c5412M c5412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5412t_closed)⟩
noncomputable def c5413M : Machine 4 := unpackMachine4 15359043477
noncomputable def c5413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fc3fff0cccf333ffc320cc8cfc00c3c3c0307c3e
noncomputable def c5413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5413t⟩
theorem c5413t_closed : every (GhostNGram.checkLocal c5413M c5413S 1) c5413t.values = true := by
  decide +kernel
noncomputable def c5413 : VerifiedNonhalting4 := ⟨c5413M,
  GhostNGram.check_neverHalts c5413M c5413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5413t_closed)⟩
noncomputable def c5414M : Machine 4 := unpackMachine4 15298291497
noncomputable def c5414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f0f3c00c3c300cf3f3c
noncomputable def c5414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcf3f33433233cfc3f
noncomputable def c5414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5414tl c5414tr
noncomputable def c5414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5414t⟩
theorem c5414tl_closed : every (GhostNGram.checkLocal c5414M c5414S 1) c5414tl.values = true := by
  decide +kernel
theorem c5414tr_closed : every (GhostNGram.checkLocal c5414M c5414S 1) c5414tr.values = true := by
  decide +kernel
theorem c5414t_closed : every (GhostNGram.checkLocal c5414M c5414S 1) c5414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5414tl c5414tr (by decide +kernel) c5414tl_closed c5414tr_closed
noncomputable def c5414 : VerifiedNonhalting4 := ⟨c5414M,
  GhostNGram.check_neverHalts c5414M c5414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5414t_closed)⟩
noncomputable def c5415M : Machine 4 := unpackMachine4 15298299497
noncomputable def c5415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c5415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d030400d3ff3ffc0004c0d
noncomputable def c5415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5415tll c5415tlr
noncomputable def c5415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3300c8332f334fcdff34c33
noncomputable def c5415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff3fcfff3f0fccff
noncomputable def c5415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c5415trl c5415trr
noncomputable def c5415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5415tl c5415tr
noncomputable def c5415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5415t⟩
theorem c5415tll_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415tll.values = true := by
  decide +kernel
theorem c5415tlr_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415tlr.values = true := by
  decide +kernel
theorem c5415tl_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5415tll c5415tlr (by decide +kernel) c5415tll_closed c5415tlr_closed
theorem c5415trl_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415trl.values = true := by
  decide +kernel
theorem c5415trr_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415trr.values = true := by
  decide +kernel
theorem c5415tr_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c5415trl c5415trr (by decide +kernel) c5415trl_closed c5415trr_closed
theorem c5415t_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5415tl c5415tr (by decide +kernel) c5415tl_closed c5415tr_closed
noncomputable def c5415 : VerifiedNonhalting4 := ⟨c5415M,
  GhostNGram.check_neverHalts c5415M c5415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5415t_closed)⟩
noncomputable def c5416M : Machine 4 := unpackMachine4 15298371497
noncomputable def c5416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc00c3c30f0f03fc
noncomputable def c5416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3fccf3f3f4332f0cfc3f
noncomputable def c5416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5416tl c5416tr
noncomputable def c5416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5416t⟩
theorem c5416tl_closed : every (GhostNGram.checkLocal c5416M c5416S 1) c5416tl.values = true := by
  decide +kernel
theorem c5416tr_closed : every (GhostNGram.checkLocal c5416M c5416S 1) c5416tr.values = true := by
  decide +kernel
theorem c5416t_closed : every (GhostNGram.checkLocal c5416M c5416S 1) c5416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5416tl c5416tr (by decide +kernel) c5416tl_closed c5416tr_closed
noncomputable def c5416 : VerifiedNonhalting4 := ⟨c5416M,
  GhostNGram.check_neverHalts c5416M c5416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5416t_closed)⟩
noncomputable def c5417M : Machine 4 := unpackMachine4 15298379497
noncomputable def c5417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03043c133f3cfc00c3c30f0f0ffc
noncomputable def c5417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffffffc3f33ffcfff0cccf33ff7ffd0cc8ff3
noncomputable def c5417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5417tl c5417tr
noncomputable def c5417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5417t⟩
theorem c5417tl_closed : every (GhostNGram.checkLocal c5417M c5417S 1) c5417tl.values = true := by
  decide +kernel
theorem c5417tr_closed : every (GhostNGram.checkLocal c5417M c5417S 1) c5417tr.values = true := by
  decide +kernel
theorem c5417t_closed : every (GhostNGram.checkLocal c5417M c5417S 1) c5417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5417tl c5417tr (by decide +kernel) c5417tl_closed c5417tr_closed
noncomputable def c5417 : VerifiedNonhalting4 := ⟨c5417M,
  GhostNGram.check_neverHalts c5417M c5417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5417t_closed)⟩
noncomputable def c5418M : Machine 4 := unpackMachine4 15307843577
noncomputable def c5418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcc3303383ce33cc0320cc8cfc00c0c3c030400e
noncomputable def c5418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5418t⟩
theorem c5418t_closed : every (GhostNGram.checkLocal c5418M c5418S 1) c5418t.values = true := by
  decide +kernel
noncomputable def c5418 : VerifiedNonhalting4 := ⟨c5418M,
  GhostNGram.check_neverHalts c5418M c5418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5418t_closed)⟩
noncomputable def c5419M : Machine 4 := unpackMachine4 15339843577
noncomputable def c5419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff0cfcfe0ff8cf3f0fbc320cc8cfc00c3c3c0304cfe
noncomputable def c5419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5419t⟩
theorem c5419t_closed : every (GhostNGram.checkLocal c5419M c5419S 1) c5419t.values = true := by
  decide +kernel
noncomputable def c5419 : VerifiedNonhalting4 := ⟨c5419M,
  GhostNGram.check_neverHalts c5419M c5419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5419t_closed)⟩
noncomputable def c5420M : Machine 4 := unpackMachine4 15355843577
noncomputable def c5420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbffc0307cfc00c3c3c33f0ffc
noncomputable def c5420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffccf333f83fe3ff8ff3
noncomputable def c5420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5420tl c5420tr
noncomputable def c5420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5420t⟩
theorem c5420tl_closed : every (GhostNGram.checkLocal c5420M c5420S 1) c5420tl.values = true := by
  decide +kernel
theorem c5420tr_closed : every (GhostNGram.checkLocal c5420M c5420S 1) c5420tr.values = true := by
  decide +kernel
theorem c5420t_closed : every (GhostNGram.checkLocal c5420M c5420S 1) c5420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5420tl c5420tr (by decide +kernel) c5420tl_closed c5420tr_closed
noncomputable def c5420 : VerifiedNonhalting4 := ⟨c5420M,
  GhostNGram.check_neverHalts c5420M c5420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5420t_closed)⟩
noncomputable def c5421M : Machine 4 := unpackMachine4 16578251237
noncomputable def c5421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3fcc8cf30fff332f334332c304030c0300c13334f32
noncomputable def c5421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5421t⟩
theorem c5421t_closed : every (GhostNGram.checkLocal c5421M c5421S 1) c5421t.values = true := by
  decide +kernel
noncomputable def c5421 : VerifiedNonhalting4 := ⟨c5421M,
  GhostNGram.check_neverHalts c5421M c5421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5421t_closed)⟩
noncomputable def c5422M : Machine 4 := unpackMachine4 16578251337
noncomputable def c5422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccd0cc8cf3c0300c100c0c3000300cd
noncomputable def c5422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5422t⟩
theorem c5422t_closed : every (GhostNGram.checkLocal c5422M c5422S 1) c5422t.values = true := by
  decide +kernel
noncomputable def c5422 : VerifiedNonhalting4 := ⟨c5422M,
  GhostNGram.check_neverHalts c5422M c5422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5422t_closed)⟩
noncomputable def c5423M : Machine 4 := unpackMachine4 16578251437
noncomputable def c5423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00c100c0c3000f30c1
noncomputable def c5423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3ccc8f32fccbcf3
noncomputable def c5423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5423tl c5423tr
noncomputable def c5423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5423t⟩
theorem c5423tl_closed : every (GhostNGram.checkLocal c5423M c5423S 1) c5423tl.values = true := by
  decide +kernel
theorem c5423tr_closed : every (GhostNGram.checkLocal c5423M c5423S 1) c5423tr.values = true := by
  decide +kernel
theorem c5423t_closed : every (GhostNGram.checkLocal c5423M c5423S 1) c5423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5423tl c5423tr (by decide +kernel) c5423tl_closed c5423tr_closed
noncomputable def c5423 : VerifiedNonhalting4 := ⟨c5423M,
  GhostNGram.check_neverHalts c5423M c5423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5423t_closed)⟩
noncomputable def c5424M : Machine 4 := unpackMachine4 16578251537
noncomputable def c5424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c5424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf33fccfcd0f04ccd0f34332
noncomputable def c5424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c5424tl c5424tr
noncomputable def c5424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5424t⟩
theorem c5424tl_closed : every (GhostNGram.checkLocal c5424M c5424S 1) c5424tl.values = true := by
  decide +kernel
theorem c5424tr_closed : every (GhostNGram.checkLocal c5424M c5424S 1) c5424tr.values = true := by
  decide +kernel
theorem c5424t_closed : every (GhostNGram.checkLocal c5424M c5424S 1) c5424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c5424tl c5424tr (by decide +kernel) c5424tl_closed c5424tr_closed
noncomputable def c5424 : VerifiedNonhalting4 := ⟨c5424M,
  GhostNGram.check_neverHalts c5424M c5424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5424t_closed)⟩
noncomputable def c5425M : Machine 4 := unpackMachine4 16578251597
noncomputable def c5425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0cc8cf30304030c0f0ccd
noncomputable def c5425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5425t⟩
theorem c5425t_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425t.values = true := by
  decide +kernel
noncomputable def c5425 : VerifiedNonhalting4 := ⟨c5425M,
  GhostNGram.check_neverHalts c5425M c5425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5425t_closed)⟩
noncomputable def c5426M : Machine 4 := unpackMachine4 16581467217
noncomputable def c5426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c038cf30ffcf320ccb332333403003070c1f337f32
noncomputable def c5426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5426t⟩
theorem c5426t_closed : every (GhostNGram.checkLocal c5426M c5426S 1) c5426t.values = true := by
  decide +kernel
noncomputable def c5426 : VerifiedNonhalting4 := ⟨c5426M,
  GhostNGram.check_neverHalts c5426M c5426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5426t_closed)⟩
noncomputable def c5427M : Machine 4 := unpackMachine4 16597467217
noncomputable def c5427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc00ec038cf30334ccd00c0c300304332
noncomputable def c5427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5427t⟩
theorem c5427t_closed : every (GhostNGram.checkLocal c5427M c5427S 1) c5427t.values = true := by
  decide +kernel
noncomputable def c5427 : VerifiedNonhalting4 := ⟨c5427M,
  GhostNGram.check_neverHalts c5427M c5427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5427t_closed)⟩
noncomputable def c5428M : Machine 4 := unpackMachine4 16613467217
noncomputable def c5428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8ccdf334332c3040cd00c0c3003070cd
noncomputable def c5428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3fcc803ec0fbcf3
noncomputable def c5428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5428tl c5428tr
noncomputable def c5428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5428t⟩
theorem c5428tl_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428tl.values = true := by
  decide +kernel
theorem c5428tr_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428tr.values = true := by
  decide +kernel
theorem c5428t_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5428tl c5428tr (by decide +kernel) c5428tl_closed c5428tr_closed
noncomputable def c5428 : VerifiedNonhalting4 := ⟨c5428M,
  GhostNGram.check_neverHalts c5428M c5428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5428t_closed)⟩
noncomputable def c5429M : Machine 4 := unpackMachine4 16629467217
noncomputable def c5429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04ccd0f34ff000c0cf00fc00c1
noncomputable def c5429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf33fcc3fec0f80fec3fb3fe
noncomputable def c5429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5429tl c5429tr
noncomputable def c5429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5429t⟩
theorem c5429tl_closed : every (GhostNGram.checkLocal c5429M c5429S 1) c5429tl.values = true := by
  decide +kernel
theorem c5429tr_closed : every (GhostNGram.checkLocal c5429M c5429S 1) c5429tr.values = true := by
  decide +kernel
theorem c5429t_closed : every (GhostNGram.checkLocal c5429M c5429S 1) c5429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5429tl c5429tr (by decide +kernel) c5429tl_closed c5429tr_closed
noncomputable def c5429 : VerifiedNonhalting4 := ⟨c5429M,
  GhostNGram.check_neverHalts c5429M c5429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5429t_closed)⟩
noncomputable def c5430M : Machine 4 := unpackMachine4 16597475217
noncomputable def c5430t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fc03ff0c3cc000e30038003f0c33400c1003343001000c03030cc0040332
noncomputable def c5430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c5430t⟩
theorem c5430t_closed : every (GhostNGram.checkLocal c5430M c5430S 2) c5430t.values = true := by
  decide +kernel
noncomputable def c5430 : VerifiedNonhalting4 := ⟨c5430M,
  GhostNGram.check_neverHalts c5430M c5430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5430t_closed)⟩
noncomputable def c5431M : Machine 4 := unpackMachine4 16629475217
noncomputable def c5431t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc03ff0c3ccc03e300ccc03f00f34300d0c3373001000c030f0003040332
noncomputable def c5431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c5431t⟩
theorem c5431t_closed : every (GhostNGram.checkLocal c5431M c5431S 2) c5431t.values = true := by
  decide +kernel
noncomputable def c5431 : VerifiedNonhalting4 := ⟨c5431M,
  GhostNGram.check_neverHalts c5431M c5431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5431t_closed)⟩
noncomputable def c5432M : Machine 4 := unpackMachine4 16578331277
noncomputable def c5432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8cfdf3f703203070c100c3c30f030c3d
noncomputable def c5432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3cc0fffcc8c3333cf0ff
noncomputable def c5432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5432tl c5432tr
noncomputable def c5432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5432t⟩
theorem c5432tl_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432tl.values = true := by
  decide +kernel
theorem c5432tr_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432tr.values = true := by
  decide +kernel
theorem c5432t_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5432tl c5432tr (by decide +kernel) c5432tl_closed c5432tr_closed
noncomputable def c5432 : VerifiedNonhalting4 := ⟨c5432M,
  GhostNGram.check_neverHalts c5432M c5432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5432t_closed)⟩
noncomputable def c5433M : Machine 4 := unpackMachine4 16578331297
noncomputable def c5433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fffcfd0cc80c100c3c0c33f7033
noncomputable def c5433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5433t⟩
theorem c5433t_closed : every (GhostNGram.checkLocal c5433M c5433S 1) c5433t.values = true := by
  decide +kernel
noncomputable def c5433 : VerifiedNonhalting4 := ⟨c5433M,
  GhostNGram.check_neverHalts c5433M c5433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5433t_closed)⟩
noncomputable def c5434M : Machine 4 := unpackMachine4 16578331337
noncomputable def c5434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f433233cfc0c00c000c30300c1
noncomputable def c5434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5434t⟩
theorem c5434t_closed : every (GhostNGram.checkLocal c5434M c5434S 1) c5434t.values = true := by
  decide +kernel
noncomputable def c5434 : VerifiedNonhalting4 := ⟨c5434M,
  GhostNGram.check_neverHalts c5434M c5434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5434t_closed)⟩
noncomputable def c5435M : Machine 4 := unpackMachine4 16578331477
noncomputable def c5435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fc3ff33cc332f0cccfff3f7c3d33f7c3c00c3c300307c32
noncomputable def c5435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5435t⟩
theorem c5435t_closed : every (GhostNGram.checkLocal c5435M c5435S 1) c5435t.values = true := by
  decide +kernel
noncomputable def c5435 : VerifiedNonhalting4 := ⟨c5435M,
  GhostNGram.check_neverHalts c5435M c5435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5435t_closed)⟩
noncomputable def c5436M : Machine 4 := unpackMachine4 16578331497
noncomputable def c5436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffccf30ccbc3333ffc3d33f7c3c00c3c300307cfd
noncomputable def c5436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5436t⟩
theorem c5436t_closed : every (GhostNGram.checkLocal c5436M c5436S 1) c5436t.values = true := by
  decide +kernel
noncomputable def c5436 : VerifiedNonhalting4 := ⟨c5436M,
  GhostNGram.check_neverHalts c5436M c5436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5436t_closed)⟩
noncomputable def c5437M : Machine 4 := unpackMachine4 16578331537
noncomputable def c5437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccf33fccffd0f04cfd0ccbffc0ff0ffc33f00300fc3c3cf3f00c1
noncomputable def c5437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5437t⟩
theorem c5437t_closed : every (GhostNGram.checkLocal c5437M c5437S 1) c5437t.values = true := by
  decide +kernel
noncomputable def c5437 : VerifiedNonhalting4 := ⟨c5437M,
  GhostNGram.check_neverHalts c5437M c5437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5437t_closed)⟩
noncomputable def c5438M : Machine 4 := unpackMachine4 16613547217
noncomputable def c5438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ccbc3e33cccfd00c3c300307cfd
noncomputable def c5438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5438t⟩
theorem c5438t_closed : every (GhostNGram.checkLocal c5438M c5438S 1) c5438t.values = true := by
  decide +kernel
noncomputable def c5438 : VerifiedNonhalting4 := ⟨c5438M,
  GhostNGram.check_neverHalts c5438M c5438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5438t_closed)⟩
noncomputable def c5439M : Machine 4 := unpackMachine4 16578371437
noncomputable def c5439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3fff3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c5439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5439t⟩
theorem c5439t_closed : every (GhostNGram.checkLocal c5439M c5439S 1) c5439t.values = true := by
  decide +kernel
noncomputable def c5439 : VerifiedNonhalting4 := ⟨c5439M,
  GhostNGram.check_neverHalts c5439M c5439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5439t_closed)⟩
noncomputable def c5440M : Machine 4 := unpackMachine4 17861443457
noncomputable def c5440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc80c100c303c30070c1
noncomputable def c5440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3c038ccef33bcf3
noncomputable def c5440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5440tl c5440tr
noncomputable def c5440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5440t⟩
theorem c5440tl_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440tl.values = true := by
  decide +kernel
theorem c5440tr_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440tr.values = true := by
  decide +kernel
theorem c5440t_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5440tl c5440tr (by decide +kernel) c5440tl_closed c5440tr_closed
noncomputable def c5440 : VerifiedNonhalting4 := ⟨c5440M,
  GhostNGram.check_neverHalts c5440M c5440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5440t_closed)⟩
noncomputable def c5441M : Machine 4 := unpackMachine4 17864651217
noncomputable def c5441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3f338cf30ffff32ccc8f32c03403003070c10cc8cce
noncomputable def c5441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5441t⟩
theorem c5441t_closed : every (GhostNGram.checkLocal c5441M c5441S 1) c5441t.values = true := by
  decide +kernel
noncomputable def c5441 : VerifiedNonhalting4 := ⟨c5441M,
  GhostNGram.check_neverHalts c5441M c5441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5441t_closed)⟩
noncomputable def c5442M : Machine 4 := unpackMachine4 17864691217
noncomputable def c5442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30ffc0cd0cc8cce030700d00c0c300cc330d
noncomputable def c5442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5442t⟩
theorem c5442t_closed : every (GhostNGram.checkLocal c5442M c5442S 1) c5442t.values = true := by
  decide +kernel
noncomputable def c5442 : VerifiedNonhalting4 := ⟨c5442M,
  GhostNGram.check_neverHalts c5442M c5442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5442t_closed)⟩
noncomputable def c5443M : Machine 4 := unpackMachine4 17864771217
noncomputable def c5443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccf33fccccecff43323f3b0fd0f0703d3fc003033c03f003043fd
noncomputable def c5443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5443t⟩
theorem c5443t_closed : every (GhostNGram.checkLocal c5443M c5443S 1) c5443t.values = true := by
  decide +kernel
noncomputable def c5443 : VerifiedNonhalting4 := ⟨c5443M,
  GhostNGram.check_neverHalts c5443M c5443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5443t_closed)⟩
noncomputable def c5444M : Machine 4 := unpackMachine4 17877443577
noncomputable def c5444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ef3cbc0efccbc320cc80f2fcf033c3cf0c3c00c0330f0f00c1
noncomputable def c5444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcf3ffcffcff30fccf3f3cfc33333bccefccfc3f
noncomputable def c5444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c5444tl c5444tr
noncomputable def c5444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c5444t⟩
theorem c5444tl_closed : every (GhostNGram.checkLocal c5444M c5444S 1) c5444tl.values = true := by
  decide +kernel
theorem c5444tr_closed : every (GhostNGram.checkLocal c5444M c5444S 1) c5444tr.values = true := by
  decide +kernel
theorem c5444t_closed : every (GhostNGram.checkLocal c5444M c5444S 1) c5444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c5444tl c5444tr (by decide +kernel) c5444tl_closed c5444tr_closed
noncomputable def c5444 : VerifiedNonhalting4 := ⟨c5444M,
  GhostNGram.check_neverHalts c5444M c5444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5444t_closed)⟩
noncomputable def c5445M : Machine 4 := unpackMachine4 17893443297
noncomputable def c5445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffccfef3f80c100c3c0c0ccb033
noncomputable def c5445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5445t⟩
theorem c5445t_closed : every (GhostNGram.checkLocal c5445M c5445S 1) c5445t.values = true := by
  decide +kernel
noncomputable def c5445 : VerifiedNonhalting4 := ⟨c5445M,
  GhostNGram.check_neverHalts c5445M c5445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5445t_closed)⟩
noncomputable def c5446M : Machine 4 := unpackMachine4 17893443337
noncomputable def c5446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cc8cfe33cfc0c00c000c30300c1
noncomputable def c5446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5446t⟩
theorem c5446t_closed : every (GhostNGram.checkLocal c5446M c5446S 1) c5446t.values = true := by
  decide +kernel
noncomputable def c5446 : VerifiedNonhalting4 := ⟨c5446M,
  GhostNGram.check_neverHalts c5446M c5446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5446t_closed)⟩
noncomputable def c5447M : Machine 4 := unpackMachine4 17893443537
noncomputable def c5447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccf33fcccfe0f043323ffbffc0ff0ffc33f00300fc3c3cf3f00c1
noncomputable def c5447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5447t⟩
theorem c5447t_closed : every (GhostNGram.checkLocal c5447M c5447S 1) c5447t.values = true := by
  decide +kernel
noncomputable def c5447 : VerifiedNonhalting4 := ⟨c5447M,
  GhostNGram.check_neverHalts c5447M c5447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5447t_closed)⟩
noncomputable def c5448M : Machine 4 := unpackMachine4 17893443577
noncomputable def c5448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33f8cf30304030f0f0332
noncomputable def c5448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5448t⟩
theorem c5448t_closed : every (GhostNGram.checkLocal c5448M c5448S 1) c5448t.values = true := by
  decide +kernel
noncomputable def c5448 : VerifiedNonhalting4 := ⟨c5448M,
  GhostNGram.check_neverHalts c5448M c5448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5448t_closed)⟩
noncomputable def c5449M : Machine 4 := unpackMachine4 17896651217
noncomputable def c5449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30ffff3e0cf8f3e33fbcc1f0340c100c30303304332
noncomputable def c5449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5449t⟩
theorem c5449t_closed : every (GhostNGram.checkLocal c5449M c5449S 1) c5449t.values = true := by
  decide +kernel
noncomputable def c5449 : VerifiedNonhalting4 := ⟨c5449M,
  GhostNGram.check_neverHalts c5449M c5449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5449t_closed)⟩
noncomputable def c5450M : Machine 4 := unpackMachine4 17909443577
noncomputable def c5450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83c10cc83f20ff0ffc00c03f033f00c1
noncomputable def c5450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0fffffef3f83fe3ff8cf3
noncomputable def c5450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5450tl c5450tr
noncomputable def c5450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5450t⟩
theorem c5450tl_closed : every (GhostNGram.checkLocal c5450M c5450S 1) c5450tl.values = true := by
  decide +kernel
theorem c5450tr_closed : every (GhostNGram.checkLocal c5450M c5450S 1) c5450tr.values = true := by
  decide +kernel
theorem c5450t_closed : every (GhostNGram.checkLocal c5450M c5450S 1) c5450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5450tl c5450tr (by decide +kernel) c5450tl_closed c5450tr_closed
noncomputable def c5450 : VerifiedNonhalting4 := ⟨c5450M,
  GhostNGram.check_neverHalts c5450M c5450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5450t_closed)⟩
noncomputable def c5451M : Machine 4 := unpackMachine4 24293443237
noncomputable def c5451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cccf3300cc00c000cc0330cc
noncomputable def c5451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccb0c13f33fcc0304332
noncomputable def c5451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c5451tll c5451tlr
noncomputable def c5451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccffefff83fecfc8ff2ffcb3fe
noncomputable def c5451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c5451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c5451trl c5451trr
noncomputable def c5451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5451tl c5451tr
noncomputable def c5451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5451t⟩
theorem c5451tll_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451tll.values = true := by
  decide +kernel
theorem c5451tlr_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451tlr.values = true := by
  decide +kernel
theorem c5451tl_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c5451tll c5451tlr (by decide +kernel) c5451tll_closed c5451tlr_closed
theorem c5451trl_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451trl.values = true := by
  decide +kernel
theorem c5451trr_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451trr.values = true := by
  decide +kernel
theorem c5451tr_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c5451trl c5451trr (by decide +kernel) c5451trl_closed c5451trr_closed
theorem c5451t_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5451tl c5451tr (by decide +kernel) c5451tl_closed c5451tr_closed
noncomputable def c5451 : VerifiedNonhalting4 := ⟨c5451M,
  GhostNGram.check_neverHalts c5451M c5451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5451t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
